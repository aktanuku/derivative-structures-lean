import DerivativeStructures.Count
import DerivativeStructures.SNF
import DerivativeStructures.Labelings
import DerivativeStructures.Completeness

/-!
# The pipeline in one statement

For a superlattice given by an HNF `H` with Smith normal form `P·H·Q = diag(D)`:

1. `H.lattice` has index `det H` (`HNF.index_lattice`), every index-`n` superlattice has
   exactly one such `H` (`HNF.equivSuperlattice`), and there are `∑_{d∣n} d·σ(d)` of them
   (`card_superlattices`);
2. labelings of the crystal with period `H.lattice` are exactly labelings of the finite
   group `ℤ/D₁ ⊕ ℤ/D₂ ⊕ ℤ/D₃` (`labelingsEquiv` below);
3. under that correspondence, translation duplicates are orbits of the group, and
   super-periodic labelings are those fixed by a nonzero group element
   (`translate_iff_orbit`, `superPeriodic_iff`).

Together these justify the paper's claim that duplicates can be removed "without
reference to the geometry of the superlattice".
-/

namespace DerivativeStructures

lemma HNF.lattice_eq_latticeOf (H : HNF) : H.lattice = latticeOf H.toMatrix := rfl

/-- **Main theorem.** Crystal labelings with period `H.lattice` correspond to labelings of
`ℤ/D₁ ⊕ ℤ/D₂ ⊕ ℤ/D₃`, where `diag(D)` is the Smith normal form of `H`. -/
noncomputable def labelingsEquiv {K : Type*} (H : HNF)
    {P Q : Matrix (Fin 3) (Fin 3) ℤ} {D : Fin 3 → ℕ} (h : IsSNF H.toMatrix P Q D) :
    {ℓ : Z3 → K // IsPeriodic H.lattice ℓ} ≃ ((∀ i, ZMod (D i)) → K) :=
  (periodicEquiv H.lattice).trans
    (Equiv.arrowCongr (quotientEquiv h).toEquiv (Equiv.refl K))

/-- The SNF diagonal multiplies out to the index `n = a·c·f`. -/
theorem prod_snf_eq_det (H : HNF) {P Q : Matrix (Fin 3) (Fin 3) ℤ} {D : Fin 3 → ℕ}
    (h : IsSNF H.toMatrix P Q D) [∀ i, NeZero (D i)] : ∏ i, D i = H.det := by
  rw [← index_latticeOf h, ← HNF.lattice_eq_latticeOf, HNF.index_lattice]

/-- For the parent lattice `ℤ³`, the superlattices in `completeness` are exactly the HNFs
of determinant `n` (§II.1). So the first component of the classification is "one HNF per
point-group orbit", as in §II.2. -/
noncomputable def superlatticeEquivHNF (n : ℕ) (hn : n ≠ 0) :
    Superlattice Z3 n ≃ {H : HNF // H.det = n} :=
  (HNF.equivSuperlattice n hn).symm

end DerivativeStructures
