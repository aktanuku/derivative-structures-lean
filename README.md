# Derivative structures in Lean 4

A Lean 4 + Mathlib formalization of the mathematical core of

> G. L. W. Hart and R. W. Forcade, *Generating derivative structures: Algorithm and
> applications*, Phys. Rev. B 77, 224115 (2008). [arXiv:0804.3544](https://arxiv.org/abs/0804.3544)

This is the paper behind `enumlib`. It has no numbered theorems. Its math lives in
Section II and the Appendix as informal claims, several of them stated without proof.
This project states those claims precisely and proves them, with no `sorry`.
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

```
lake exe cache get   # prebuilt Mathlib
lake build
```

## What the paper claims, and where it is proved

| Paper | Claim | Lean | Notes |
|---|---|---|---|
| §II.1, Eq. (1) | Lower-triangular HNF with `0 ≤ b < c`, `0 ≤ d, e < f` | `HNF` | |
| §II.1 | `det H = a·c·f` is the index of the superlattice | `HNF.index_lattice` | Proved via a fundamental box `[0,a)×[0,c)×[0,f)` |
| §II.1, Appendix | Each superlattice of index `n` has exactly one HNF basis | `HNF.equivSuperlattice` | Paper cites Santoro and Mighell, no proof |
| §II.1, Eq. (2) | Number of HNFs of determinant `n` is `∑_{d∣n} d·σ(d)` (A001001) | `card_hnf`, `card_superlattices` | Table 3 values checked by `decide` |
| Appendix (SNF) | `x ↦ P·x mod D` has kernel `S` | `ker_snfMap` | |
| Appendix (SNF) | ...and is onto, so `L/S ≅ ⊕ ℤ/Dᵢᵢ` | `snfMap_surjective`, `quotientEquiv` | **The paper never argues surjectivity** |
| Appendix | `∏ Dᵢᵢ = |det M|` | `index_latticeOf`, `prod_snf_eq_det` | |
| Appendix | `[[2,0],[1,4]]` → `ℤ/8`, `diag(2,4)` → `ℤ/2 ⊕ ℤ/4` | examples in `SNF.lean` | |
| §II.3.2 | `S`-periodic labelings of `L` = labelings of `G = L/S` | `periodicEquiv` | |
| §II.3.3 | Translation duplicates = `G`-orbits | `translate_iff_orbit` | |
| §II.3.5 | Super-periodic ⇔ fixed by a nonzero `g ∈ G` | `superPeriodic_iff` | |
| §II.3.5 | A super-periodic labeling is a smaller-index structure | `periods_index_lt` | |
| §II.3.2 | 1D example `ℤ/4ℤ`: `abab` fixed by `2`; `aaab ~ abaa` | examples in `Labelings.lean` | |
| §II (pipeline) | Labelings with period `H` = labelings of `ℤ/D₁ ⊕ ℤ/D₂ ⊕ ℤ/D₃` | `labelingsEquiv` | Combines HNF, SNF and labelings |
| §II.2 | Superlattices are equivalent iff a point-group rotation maps one onto the other | `superlattice_equiv_iff` | |
| §II.3.6, Eq. (3) | A rotation fixing `S` acts on `G` by `y ↦ (P·R·P⁻¹)·y mod D` | `snfMap_rotate`, `quotientEquiv_congr` | Well-defined on `G` because `R·S = S` |
| §I, §V | **"Formally complete"**: every derivative structure appears exactly once up to symmetry | `completeness` | **Claimed in the paper, never proved** |

## The completeness theorem (`Completeness.lean`)

The definitions:
- **Derivative structure of index `n`:** a labeling `ℓ : L → K` whose full group of
  translational periods has index `n`, so its primitive cell has exactly `n` sites.
- **Symmetry group:** `Sym L K` is the group of maps `x ↦ r·x + t` together with a label
  permutation `π`.
- **Equivalence:** two structures are equivalent when an element of a subgroup
  `Γ ≤ Sym L K` carries one to the other. For the paper, `Γ = paperGroup R Λ`: the
  parent space group with point group `R`, times the allowed label exchanges `Λ`. The
  theorems hold for **every** subgroup `Γ`.

`completeness` is a bijection

    Γ-classes of derivative structures of index n
      ≃ Σ (a Γ-class of index-n superlattices, with representative S),
          orbits of the stabilizer of S on primitive labelings of G = L/S

It has three ingredients:

1. **`orbitFibration`.** For a `G`-equivariant map `f : X → Y`, the orbits on `X`
   correspond to pairs (an orbit `[y]`, an orbit of the stabilizer of `y` on `f⁻¹(y)`).
   It is applied to `ℓ ↦ periods ℓ`, which is equivariant by `periods_smul`.
2. **`fiberEquiv`.** Structures whose period lattice is exactly `S` correspond to the
   labelings of `L/S` that no nonzero translation fixes. These are the labelings that
   survive the paper's super-periodicity filter (§II.3.5).
3. **`smul_primLabeling`.** The stabilizer acts on these labelings by
   `φ ↦ π ∘ φ ∘ (q ↦ r̄⁻¹(q − [t]))`. That is a translation of `G` (§II.3.3), the
   rotation `r̄` induced on `G` (§II.3.6, written in SNF coordinates by Eq. (3)), and a
   label permutation (§II.3.4). For the paper's group, the stabilizer contains every
   translation and every allowed exchange, and its rotations are exactly those fixing
   `S` (`mem_stabilizer_paperGroup`, `translation_mem_stabilizer`,
   `labelPerm_mem_stabilizer`).

So the algorithm's output, one HNF per point-group orbit (`superlatticeEquivHNF`) and
then one labeling per orbit of the induced action, is in bijection with the equivalence
classes of derivative structures. It is complete and has no duplicates.

## Modeling notes for completeness

- In this Mathlib, `AddAut L` carries an additive group structure (`e₁ + e₂ =
  e₂.trans e₁`), so the point group is an `AddSubgroup (AddAut L)`.
- The incomplete-labeling filter (§II.3.1: every one of the `k` labels must appear)
  selects a `Γ`-invariant subset. The theorem restricts to it unchanged, but that
  restriction is not spelled out in Lean.
- The theorem is about the orbits the algorithm computes, not about the Fortran code.
  It does not show that enumlib's sequential, hash-based removal of duplicates
  computes those orbits. That would mean verifying the implementation.

## Not formalized

- The closed-form product in Eq. (2), the `P₃` partition count for SNFs, the linear
  run-time claim, and all empirical and asymptotic claims (§III–IV, Tables 4–7).

## Modeling choices

- **Parent lattice in coordinates.** The parent is `ℤ³` (`A = I`). A general parent
  `A·ℤ³` is isomorphic to `ℤ³` as a group, and every result here is group-theoretic.
- **Labeling results are general.** `Labelings.lean` works for any abelian group `L`,
  any subgroup `S` and any label type `K`, not just ℤ³.
- **SNF in any dimension.** `SNF.lean` works in dimension `k`. It assumes a factorization
  `P·M·Q = diag(D)` is given and does not need the divisibility chain `D₁ ∣ D₂ ∣ …`. The
  existence of an SNF is in Mathlib (`Submodule.smithNormalForm`).
- **One notation clash resolved.** The paper uses `R` for both the SNF column transform
  and a rotation, and `L` for both the left transform and the lattice. Here the column
  transform is `Q`, the rotation is `R` (its matrix) or `r` (the map), the left
  transform is `P`, and the lattice is `L`.

