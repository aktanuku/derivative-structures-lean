import Mathlib

/-!
# Section II.3.2 and the Appendix: the quotient group via the Smith normal form

The paper finds the finite group `G = L/S` from the Smith normal form `D = P·M·Q` of the
superlattice matrix `M` (`P`, `Q` unimodular). Its map is

    x ↦ P·x  (row `i` reduced modulo `Dᵢᵢ`),

and it applies the first isomorphism theorem. The paper shows the kernel is `S` but
never argues that the map is onto. We prove both and get `L/S ≃+ ⨁ ℤ/Dᵢᵢ`.

This is stated in any dimension `k`. It does not use the divisibility chain
`D₁₁ ∣ D₂₂ ∣ …`, which is needed only for uniqueness of the SNF, not for the isomorphism.
-/

namespace DerivativeStructures

open Matrix

variable {k : ℕ} (M P Q : Matrix (Fin k) (Fin k) ℤ) (D : Fin k → ℕ)

/-- A Smith-normal-form factorisation `P·M·Q = diag(D)` with `P` and `Q` unimodular. -/
structure IsSNF : Prop where
  unitP : IsUnit P.det
  unitQ : IsUnit Q.det
  eq : P * M * Q = diagonal (fun i => (D i : ℤ))

/-- The superlattice `S = M·ℤᵏ` spanned by the columns of `M`. -/
def latticeOf : AddSubgroup (Fin k → ℤ) := (mulVecLin M).range.toAddSubgroup

/-- The paper's map from the parent lattice to `G = ⨁ ℤ/Dᵢᵢ`. -/
def snfMap : (Fin k → ℤ) →+ (∀ i, ZMod (D i)) where
  toFun x i := ((P *ᵥ x) i : ZMod (D i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mulVec_add]

variable {M P Q D}

/-- **The SNF map is onto.** The paper leaves this step out. -/
theorem snfMap_surjective (h : IsSNF M P Q D) : Function.Surjective (snfMap P D) := by
  intro g
  -- lift each coordinate to ℤ, then undo `P`
  choose y hy using fun i => ZMod.intCast_surjective (g i)
  refine ⟨P⁻¹ *ᵥ y, ?_⟩
  ext i
  simp [snfMap, mulVec_mulVec, mul_nonsing_inv _ h.unitP, hy]

/-- **The kernel of the SNF map is the superlattice.** -/
theorem ker_snfMap (h : IsSNF M P Q D) : (snfMap P D).ker = latticeOf M := by
  ext x
  simp only [AddMonoidHom.mem_ker, latticeOf, Submodule.mem_toAddSubgroup,
    LinearMap.mem_range, mulVecLin_apply]
  have hP : P⁻¹ * P = 1 := nonsing_inv_mul _ h.unitP
  have hQ : Q * Q⁻¹ = 1 := mul_nonsing_inv _ h.unitQ
  constructor
  · intro hx
    -- every coordinate of `P·x` is divisible by `Dᵢᵢ`, so `P·x = D·z`
    have hdiv : ∀ i, (D i : ℤ) ∣ (P *ᵥ x) i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hx i)
    choose z hz using hdiv
    refine ⟨Q *ᵥ z, ?_⟩
    -- `M·Q = P⁻¹·D`, hence `M·(Q·z) = P⁻¹·D·z = P⁻¹·P·x = x`
    have hMQ : M * Q = P⁻¹ * diagonal (fun i => (D i : ℤ)) := by
      rw [← h.eq, Matrix.mul_assoc P, ← Matrix.mul_assoc P⁻¹, hP, Matrix.one_mul]
    have hDz : diagonal (fun i => (D i : ℤ)) *ᵥ z = P *ᵥ x := by
      ext i; simp [mulVec_diagonal, hz i]
    rw [mulVec_mulVec, hMQ, ← mulVec_mulVec, hDz, mulVec_mulVec, hP, one_mulVec]
  · rintro ⟨y, rfl⟩
    -- `P·M·y = D·(Q⁻¹·y)` is divisible coordinatewise by `D`
    have : P *ᵥ (M *ᵥ y) = diagonal (fun i => (D i : ℤ)) *ᵥ (Q⁻¹ *ᵥ y) := by
      rw [← h.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (P * M), hQ,
        Matrix.mul_one]
    ext i
    simp only [snfMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, this, mulVec_diagonal,
      Pi.zero_apply, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- **Appendix (SNF).** `L/S ≅ ℤ/D₁₁ ⊕ ⋯ ⊕ ℤ/Dₖₖ`. -/
noncomputable def quotientEquiv (h : IsSNF M P Q D) :
    (Fin k → ℤ) ⧸ latticeOf M ≃+ ∀ i, ZMod (D i) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_snfMap h).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (snfMap_surjective h))

/-- The index of the superlattice is `∏ Dᵢᵢ`, the order of `G`. -/
theorem index_latticeOf (h : IsSNF M P Q D) [∀ i, NeZero (D i)] :
    (latticeOf M).index = ∏ i, D i := by
  rw [AddSubgroup.index, Nat.card_congr (quotientEquiv h).toEquiv, Nat.card_pi]
  simp

/-! ### Eq. (3): rotations in Smith-normal-form coordinates (§II.3.6)

A rotation that maps the superlattice to itself permutes the elements of `G`. The paper
computes this permutation in SNF coordinates as `G' = P·R·P⁻¹·G` (Eq. (3), with parent
basis `A = I`). Here `R` is the rotation's integer matrix in lattice coordinates. -/

/-- Reduce an integer vector coordinatewise modulo `D`. -/
def reduceMod (D : Fin k → ℕ) (y : Fin k → ℤ) : ∀ i, ZMod (D i) := fun i => (y i : ZMod (D i))

lemma snfMap_apply (x : Fin k → ℤ) : snfMap P D x = reduceMod D (P *ᵥ x) := rfl

/-- **Eq. (3).** Let the integer matrix `R` map the superlattice `S = M·ℤᵏ` into itself.
If `y` is any integer vector representing the group element `g = [x]` in SNF
coordinates, then `[R·x]` is represented by `(P·R·P⁻¹)·y`. -/
theorem snfMap_rotate (h : IsSNF M P Q D) (R : Matrix (Fin k) (Fin k) ℤ)
    (hR : ∀ s ∈ latticeOf M, R *ᵥ s ∈ latticeOf M) (x y : Fin k → ℤ)
    (hy : reduceMod D y = snfMap P D x) :
    snfMap P D (R *ᵥ x) = reduceMod D ((P * R * P⁻¹) *ᵥ y) := by
  -- `P⁻¹·y` represents the same element of `G` as `x`
  have hx' : snfMap P D (P⁻¹ *ᵥ y) = snfMap P D x := by
    rw [← hy, snfMap_apply, mulVec_mulVec, mul_nonsing_inv _ h.unitP, one_mulVec]
  have hmem : x - P⁻¹ *ᵥ y ∈ latticeOf M := by
    rw [← ker_snfMap h, AddMonoidHom.mem_ker, map_sub, hx', sub_self]
  -- so `R·x` and `R·P⁻¹·y` do too, because `R` preserves `S`
  have hRmem := hR _ hmem
  rw [← ker_snfMap h, AddMonoidHom.mem_ker, mulVec_sub, map_sub, sub_eq_zero] at hRmem
  rw [hRmem, snfMap_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- **Eq. (3), on the quotient.** Under `L/S ≅ ⨁ ℤ/Dᵢ`, the automorphism of `L/S` induced
by a rotation `r` with matrix `R` is `y ↦ (P·R·P⁻¹)·y mod D`. -/
theorem quotientEquiv_congr (h : IsSNF M P Q D) (r : (Fin k → ℤ) ≃+ (Fin k → ℤ))
    (R : Matrix (Fin k) (Fin k) ℤ) (hrR : ∀ v, r v = R *ᵥ v)
    (hr : (latticeOf M).map (r : (Fin k → ℤ) →+ (Fin k → ℤ)) = latticeOf M)
    (q : (Fin k → ℤ) ⧸ latticeOf M) (y : Fin k → ℤ) (hy : reduceMod D y = quotientEquiv h q) :
    quotientEquiv h (QuotientAddGroup.congr _ _ r hr q) = reduceMod D ((P * R * P⁻¹) *ᵥ y) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hR : ∀ s ∈ latticeOf M, R *ᵥ s ∈ latticeOf M := fun s hs => by
      rw [← hrR, ← hr]; exact AddSubgroup.mem_map_of_mem _ hs
    show snfMap P D (r x) = _
    rw [hrR]
    exact snfMap_rotate h R hR x y hy

/-! ### The paper's worked example (Appendix)

`H₁ = [[2,0],[1,4]]` has SNF `diag(1, 8)`, so `ℤ²/H₁ℤ² ≅ ℤ/1 ⊕ ℤ/8 ≅ ℤ/8`. -/

/-- The unimodular transforms that bring `H₁` to `diag(1, 8)`. -/
example : IsSNF !![2, 0; 1, 4] !![0, 1; -1, 2] !![1, -4; 0, 1] ![1, 8] where
  unitP := by simp [det_fin_two]
  unitQ := by simp [det_fin_two]
  eq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `H₀ = diag(2,4)` is already in SNF, so its quotient is `ℤ/2 ⊕ ℤ/4`. -/
example : IsSNF !![2, 0; 0, 4] 1 1 ![2, 4] where
  unitP := by simp
  unitQ := by simp
  eq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

end DerivativeStructures
