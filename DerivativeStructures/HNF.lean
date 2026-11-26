import Mathlib

/-!
# Section II.1 and the Appendix: superlattices and Hermite normal forms

Hart & Forcade, *Generating derivative structures: algorithm and applications*,
arXiv:0804.3544.

A *superlattice* of the parent lattice `ℤ³` is a subgroup of finite index. The paper
says, citing Santoro and Mighell and without proof, that every superlattice of index `n`
has exactly one basis in lower-triangular Hermite normal form

    H = ⎡a 0 0⎤
        ⎢b c 0⎥      0 ≤ b < c,   0 ≤ d, e < f,   a·c·f = n,
        ⎣d e f⎦

with the columns of `H` as the basis vectors. This file proves that statement as
`HNF.equivSuperlattice`: a bijection between HNFs of determinant `n` and subgroups of
`ℤ³` of index `n`.

We use coordinates on the parent lattice, so the parent basis `A` is the identity. A
general parent lattice `A·ℤ³` is isomorphic to `ℤ³` as a group, so nothing is lost.
-/

namespace DerivativeStructures

/-- The parent lattice in lattice coordinates. -/
abbrev Z3 := Fin 3 → ℤ

/-- A 3×3 lower-triangular integer matrix in Hermite normal form (Eq. (1) of the paper).
The entries are named as in the paper. -/
@[ext]
structure HNF where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  ha : 0 < a
  hb : b < c
  hd : d < f
  he : e < f
  deriving DecidableEq

namespace HNF

variable (H : HNF)

/-- The determinant `a·c·f`, which is the index `n` of the superlattice. -/
def det : ℕ := H.a * H.c * H.f

lemma c_pos : 0 < H.c := by have := H.hb; omega
lemma f_pos : 0 < H.f := by have := H.hd; omega

/-- The matrix `H`. Its columns are the basis of the superlattice. -/
def toMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(H.a : ℤ), 0, 0; (H.b : ℤ), H.c, 0; (H.d : ℤ), H.e, H.f]

lemma det_toMatrix : H.toMatrix.det = H.det := by
  simp [toMatrix, Matrix.det_fin_three, det]

/-- The superlattice spanned by the columns of `H`, written `B = A·H` in the paper. -/
def lattice : AddSubgroup Z3 := (Matrix.mulVecLin H.toMatrix).range.toAddSubgroup

lemma mem_lattice_iff (x : Z3) :
    x ∈ H.lattice ↔ ∃ α β γ : ℤ,
      x 0 = H.a * α ∧ x 1 = H.b * α + H.c * β ∧ x 2 = H.d * α + H.e * β + H.f * γ := by
  simp only [lattice, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_, ?_⟩ <;>
      simp [toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rintro ⟨α, β, γ, h0, h1, h2⟩
    refine ⟨![α, β, γ], ?_⟩
    ext i; fin_cases i <;>
      simp [toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- A lattice vector with first coordinate `0` uses no multiple of the first column. -/
lemma mem_lattice_of_zero {x : Z3} (hx : x ∈ H.lattice) (h0 : x 0 = 0) :
    ∃ β γ : ℤ, x 1 = H.c * β ∧ x 2 = H.e * β + H.f * γ := by
  obtain ⟨α, β, γ, e0, e1, e2⟩ := (H.mem_lattice_iff x).1 hx
  have hα : α = 0 := by
    have := H.ha
    rcases mul_eq_zero.1 (e0.symm.trans h0) with h | h
    · omega
    · exact h
  subst hα
  exact ⟨β, γ, by simpa using e1, by simpa using e2⟩

/-- A lattice vector on the third axis is a multiple of `f`. -/
lemma dvd_of_mem_axis {x : Z3} (hx : x ∈ H.lattice) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    (H.f : ℤ) ∣ x 2 := by
  obtain ⟨β, γ, e1, e2⟩ := H.mem_lattice_of_zero hx h0
  have hβ : β = 0 := by
    have := H.c_pos
    rcases mul_eq_zero.1 (e1.symm.trans h1) with h | h
    · omega
    · exact h
  subst hβ
  exact ⟨γ, by simpa using e2⟩

/-- The three columns of `H` lie in the lattice. -/
lemma col0_mem : ![(H.a : ℤ), H.b, H.d] ∈ H.lattice :=
  (H.mem_lattice_iff _).2 ⟨1, 0, 0, by simp, by simp, by simp⟩
lemma col1_mem : ![(0 : ℤ), H.c, H.e] ∈ H.lattice :=
  (H.mem_lattice_iff _).2 ⟨0, 1, 0, by simp, by simp, by simp⟩
lemma col2_mem : ![(0 : ℤ), 0, H.f] ∈ H.lattice :=
  (H.mem_lattice_iff _).2 ⟨0, 0, 1, by simp, by simp, by simp⟩

/-- The lattice is the smallest subgroup containing the three columns. -/
lemma lattice_le {S : AddSubgroup Z3} (h0 : ![(H.a : ℤ), H.b, H.d] ∈ S)
    (h1 : ![(0 : ℤ), H.c, H.e] ∈ S) (h2 : ![(0 : ℤ), 0, H.f] ∈ S) : H.lattice ≤ S := by
  intro x hx
  obtain ⟨α, β, γ, e0, e1, e2⟩ := (H.mem_lattice_iff x).1 hx
  have : x = α • ![(H.a : ℤ), H.b, H.d] + β • ![(0 : ℤ), H.c, H.e] +
      γ • ![(0 : ℤ), 0, H.f] := by
    ext i; fin_cases i <;> simp [e0, e1, e2] <;> ring
  rw [this]
  exact S.add_mem (S.add_mem (S.zsmul_mem h0 α) (S.zsmul_mem h1 β)) (S.zsmul_mem h2 γ)

/-! ### The fundamental box

Every point of `ℤ³` is congruent modulo `H.lattice` to exactly one point of the box
`[0,a) × [0,c) × [0,f)`. This is the division algorithm applied one coordinate at a
time. It gives the index of `H.lattice`, and it is the engine of the existence proof. -/

/-- The box `[0,a) × [0,c) × [0,f)`. -/
abbrev Box := Fin H.a × Fin H.c × Fin H.f

/-- The point of `ℤ³` with coordinates given by a box element. -/
def boxPt (r : H.Box) : Z3 := ![(r.1 : ℤ), (r.2.1 : ℤ), (r.2.2 : ℤ)]

/-- Two integers in `[0, m)` that are congruent modulo `m` are equal. -/
lemma eq_of_dvd_sub {m x y : ℕ} (hx : x < m) (hy : y < m) (h : (m : ℤ) ∣ (x : ℤ) - y) :
    x = y := by
  obtain ⟨k, hk⟩ := h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; omega
  · nlinarith

/-- Distinct box points are distinct modulo the lattice. -/
lemma boxPt_injective {r s : H.Box} (h : H.boxPt r - H.boxPt s ∈ H.lattice) : r = s := by
  obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := r
  obtain ⟨⟨s0, hs0⟩, ⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := s
  obtain ⟨α, β, γ, e0, e1, e2⟩ := (H.mem_lattice_iff _).1 h
  simp only [boxPt, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have h0 : r0 = s0 := eq_of_dvd_sub hr0 hs0 ⟨α, e0⟩
  subst h0
  have hα : α = 0 := by
    have := H.ha
    rcases mul_eq_zero.1 (show (H.a : ℤ) * α = 0 by linarith) with h | h
    · omega
    · exact h
  subst hα
  have h1 : r1 = s1 := eq_of_dvd_sub hr1 hs1 ⟨β, by linarith⟩
  subst h1
  have hβ : β = 0 := by
    have := H.c_pos
    rcases mul_eq_zero.1 (show (H.c : ℤ) * β = 0 by linarith) with h | h
    · omega
    · exact h
  subst hβ
  have h2 : r2 = s2 := eq_of_dvd_sub hr2 hs2 ⟨γ, by linarith⟩
  subst h2
  rfl

/-- Every point is congruent modulo the lattice to some box point. -/
lemma exists_boxPt (x : Z3) : ∃ r : H.Box, x - H.boxPt r ∈ H.lattice := by
  have ha := H.ha
  have hc := H.c_pos
  have hf := H.f_pos
  -- reduce coordinate 0 mod a, then coordinate 1 mod c, then coordinate 2 mod f
  obtain ⟨α, hα⟩ : ∃ α, α = x 0 / H.a := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = x 1 - H.b * α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = y1 / H.c := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = x 2 - H.d * α - H.e * β := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = y2 / H.f := ⟨_, rfl⟩
  have q0 := Int.emod_add_mul_ediv (x 0) H.a
  have q1 := Int.emod_add_mul_ediv y1 H.c
  have q2 := Int.emod_add_mul_ediv y2 H.f
  have n0 : 0 ≤ x 0 % H.a := Int.emod_nonneg _ (by omega)
  have n1 : 0 ≤ y1 % H.c := Int.emod_nonneg _ (by omega)
  have n2 : 0 ≤ y2 % H.f := Int.emod_nonneg _ (by omega)
  have l0 : x 0 % H.a < H.a := Int.emod_lt_of_pos _ (by omega)
  have l1 : y1 % H.c < H.c := Int.emod_lt_of_pos _ (by omega)
  have l2 : y2 % H.f < H.f := Int.emod_lt_of_pos _ (by omega)
  refine ⟨(⟨(x 0 % H.a).toNat, by omega⟩, ⟨(y1 % H.c).toNat, by omega⟩,
    ⟨(y2 % H.f).toNat, by omega⟩), (H.mem_lattice_iff _).2 ⟨α, β, γ, ?_, ?_, ?_⟩⟩ <;>
    simp only [boxPt, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.toNat_of_nonneg n0,
      Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2] <;>
    subst hα hβ hγ <;> linarith

/-- **The index of the HNF superlattice is `det H = a·c·f`** (Section II.1). -/
theorem index_lattice : H.lattice.index = H.det := by
  have hbij : Function.Bijective (fun r : H.Box => (H.boxPt r : Z3 ⧸ H.lattice)) := by
    constructor
    · intro r s hrs
      apply H.boxPt_injective
      have := QuotientAddGroup.eq.1 hrs.symm
      rwa [neg_add_eq_sub] at this
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨r, hr⟩ := H.exists_boxPt x
        refine ⟨r, QuotientAddGroup.eq.2 ?_⟩
        rwa [neg_add_eq_sub]
  rw [AddSubgroup.index, ← Nat.card_eq_of_bijective _ hbij]
  simp [Nat.card_eq_fintype_card, det, mul_assoc]

/-! ### Uniqueness: an HNF is determined by its lattice -/

/-- **HNF uniqueness.** Two HNFs with the same lattice are equal. -/
theorem lattice_injective : Function.Injective HNF.lattice := by
  intro H H' hL
  -- `f` is the generator of the lattice's intersection with the third axis
  have hf : H.f = H'.f := by
    have h1 := H.dvd_of_mem_axis (hL ▸ H'.col2_mem) (by simp) (by simp)
    have h2 := H'.dvd_of_mem_axis (hL ▸ H.col2_mem) (by simp) (by simp)
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2
    exact Nat.dvd_antisymm (by exact_mod_cast h1) (by exact_mod_cast h2)
  -- `c` is the generator of the lattice's projection onto the second coordinate,
  -- restricted to vectors with first coordinate `0`
  have hc : H.c = H'.c := by
    obtain ⟨β, -, h1, -⟩ := H.mem_lattice_of_zero (hL ▸ H'.col1_mem) (by simp)
    obtain ⟨β', -, h2, -⟩ := H'.mem_lattice_of_zero (hL ▸ H.col1_mem) (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨β, h1⟩)
      (Int.natCast_dvd_natCast.1 ⟨β', h2⟩)
  have ha : H.a = H'.a := by
    obtain ⟨α, -, -, h1, -⟩ := (H.mem_lattice_iff _).1 (hL ▸ H'.col0_mem)
    obtain ⟨α', -, -, h2, -⟩ := (H'.mem_lattice_iff _).1 (hL ▸ H.col0_mem)
    simp only [Matrix.cons_val_zero] at h1 h2
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨α, h1⟩)
      (Int.natCast_dvd_natCast.1 ⟨α', h2⟩)
  -- `e`: the difference of the second columns lies on the third axis
  have he : H.e = H'.e := by
    have hm : ![(0 : ℤ), H'.c, H'.e] - ![(0 : ℤ), H.c, H.e] ∈ H.lattice :=
      H.lattice.sub_mem (hL ▸ H'.col1_mem) H.col1_mem
    have := H.dvd_of_mem_axis hm (by simp) (by simp [hc])
    simp only [Pi.sub_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    exact (eq_of_dvd_sub H'.he (hf ▸ H.he) (hf ▸ this)).symm
  -- `b`, then `d`: the difference of the first columns
  have hm : ![(H'.a : ℤ), H'.b, H'.d] - ![(H.a : ℤ), H.b, H.d] ∈ H.lattice :=
    H.lattice.sub_mem (hL ▸ H'.col0_mem) H.col0_mem
  have hb : H.b = H'.b := by
    obtain ⟨β, -, h1, -⟩ := H.mem_lattice_of_zero hm (by simp [ha])
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [hc] at h1
    exact (eq_of_dvd_sub H'.hb (hc ▸ H.hb) ⟨β, h1⟩).symm
  have hd : H.d = H'.d := by
    have := H.dvd_of_mem_axis hm (by simp [ha]) (by simp [hb])
    simp only [Pi.sub_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    exact (eq_of_dvd_sub H'.hd (hf ▸ H.hd) (hf ▸ this)).symm
  exact HNF.ext ha hb hc hd he hf

/-! ### Existence: every superlattice has an HNF basis -/

section Existence

variable {S : AddSubgroup Z3} (hS : S.index ≠ 0)

open scoped Classical

omit hS in
/-- `n·ℤ³ ⊆ S` when `S` has index `n`. -/
lemma index_smul_mem (x : Z3) : (S.index : ℤ) • x ∈ S := by
  have := AddSubgroup.nsmul_index_mem S x
  simpa [natCast_zsmul] using this

include hS in
lemma exists_f : ∃ t : ℕ, 0 < t ∧ ![(0 : ℤ), 0, t] ∈ S :=
  ⟨S.index, Nat.pos_of_ne_zero hS, by
    simpa using index_smul_mem ![(0 : ℤ), 0, 1]⟩

/-- `f`: the least positive `t` with `(0, 0, t) ∈ S`. -/
noncomputable def fS : ℕ := Nat.find (exists_f hS)

lemma fS_spec : 0 < fS hS ∧ ![(0 : ℤ), 0, fS hS] ∈ S := Nat.find_spec (exists_f hS)

include hS in
lemma exists_c : ∃ t : ℕ, 0 < t ∧ ∃ u : ℤ, ![(0 : ℤ), t, u] ∈ S :=
  ⟨S.index, Nat.pos_of_ne_zero hS, 0, by
    simpa using index_smul_mem ![(0 : ℤ), 1, 0]⟩

/-- `c`: the least positive `t` with `(0, t, u) ∈ S` for some `u`. -/
noncomputable def cS : ℕ := Nat.find (exists_c hS)

lemma cS_spec : 0 < cS hS ∧ ∃ u : ℤ, ![(0 : ℤ), cS hS, u] ∈ S :=
  Nat.find_spec (exists_c hS)

include hS in
lemma exists_a : ∃ t : ℕ, 0 < t ∧ ∃ u w : ℤ, ![(t : ℤ), u, w] ∈ S :=
  ⟨S.index, Nat.pos_of_ne_zero hS, 0, 0, by
    simpa using index_smul_mem ![(1 : ℤ), 0, 0]⟩

/-- `a`: the least positive `t` with `(t, u, w) ∈ S` for some `u, w`. -/
noncomputable def aS : ℕ := Nat.find (exists_a hS)

lemma aS_spec : 0 < aS hS ∧ ∃ u w : ℤ, ![(aS hS : ℤ), u, w] ∈ S :=
  Nat.find_spec (exists_a hS)

/-- Reduce the last coordinate of a vector of `S` modulo `f`. -/
lemma reduce_last {x : Z3} (hx : x ∈ S) :
    ![x 0, x 1, x 2 % (fS hS : ℤ)] ∈ S := by
  have : ![x 0, x 1, x 2 % (fS hS : ℤ)] =
      x - (x 2 / (fS hS : ℤ)) • ![(0 : ℤ), 0, fS hS] := by
    have := Int.emod_add_mul_ediv (x 2) (fS hS)
    ext i; fin_cases i <;> simp; linarith
  rw [this]
  exact S.sub_mem hx (S.zsmul_mem (fS_spec hS).2 _)

/-- `e`, reduced into `[0, f)`. -/
noncomputable def eS : ℕ := ((cS_spec hS).2.choose % (fS hS : ℤ)).toNat

lemma emod_f_nonneg (z : ℤ) : 0 ≤ z % (fS hS : ℤ) :=
  Int.emod_nonneg _ (by have := (fS_spec hS).1; omega)
lemma emod_f_lt (z : ℤ) : z % (fS hS : ℤ) < fS hS :=
  Int.emod_lt_of_pos _ (by have := (fS_spec hS).1; omega)

lemma eS_lt : eS hS < fS hS := by
  have := emod_f_lt hS (cS_spec hS).2.choose
  have := emod_f_nonneg hS (cS_spec hS).2.choose
  simp only [eS]; omega

lemma col1S_mem : ![(0 : ℤ), cS hS, eS hS] ∈ S := by
  have := reduce_last hS (cS_spec hS).2.choose_spec
  simpa [eS, Int.toNat_of_nonneg (emod_f_nonneg hS _)] using this

/-- `b` and `d`, reduced into `[0, c)` and `[0, f)`. -/
noncomputable def bdS : ℤ × ℤ :=
  let u := (aS_spec hS).2.choose
  let w := (aS_spec hS).2.choose_spec.choose
  (u % (cS hS : ℤ), w - (u / (cS hS : ℤ)) * eS hS)

noncomputable def bS : ℕ := (bdS hS).1.toNat
noncomputable def dS : ℕ := ((bdS hS).2 % (fS hS : ℤ)).toNat

lemma emod_c_nonneg (z : ℤ) : 0 ≤ z % (cS hS : ℤ) :=
  Int.emod_nonneg _ (by have := (cS_spec hS).1; omega)
lemma emod_c_lt (z : ℤ) : z % (cS hS : ℤ) < cS hS :=
  Int.emod_lt_of_pos _ (by have := (cS_spec hS).1; omega)

lemma bS_lt : bS hS < cS hS := by
  have := emod_c_lt hS (aS_spec hS).2.choose
  have := emod_c_nonneg hS (aS_spec hS).2.choose
  simp only [bS, bdS]; omega

lemma dS_lt : dS hS < fS hS := by
  have := emod_f_lt hS (bdS hS).2
  have := emod_f_nonneg hS (bdS hS).2
  simp only [dS]; omega

lemma col0S_mem : ![(aS hS : ℤ), bS hS, dS hS] ∈ S := by
  set u := (aS_spec hS).2.choose
  set w := (aS_spec hS).2.choose_spec.choose
  have hw : ![(aS hS : ℤ), u, w] ∈ S := (aS_spec hS).2.choose_spec.choose_spec
  -- first reduce `u` modulo `c` using the second column
  have hv : ![(aS hS : ℤ), (bdS hS).1, (bdS hS).2] ∈ S := by
    have : ![(aS hS : ℤ), (bdS hS).1, (bdS hS).2] =
        ![(aS hS : ℤ), u, w] - (u / (cS hS : ℤ)) • ![(0 : ℤ), cS hS, eS hS] := by
      have := Int.emod_add_mul_ediv u (cS hS)
      ext i; fin_cases i <;> simp [bdS, u, w]; linarith
    rw [this]
    exact S.sub_mem hw (S.zsmul_mem (col1S_mem hS) _)
  -- then reduce the last coordinate modulo `f`
  have := reduce_last hS hv
  simpa [bS, dS, Int.toNat_of_nonneg (emod_f_nonneg hS _),
    Int.toNat_of_nonneg (emod_c_nonneg hS _), bdS] using this

/-- The HNF constructed from a finite-index subgroup `S`. -/
noncomputable def ofSubgroup : HNF where
  a := aS hS
  b := bS hS
  c := cS hS
  d := dS hS
  e := eS hS
  f := fS hS
  ha := (aS_spec hS).1
  hb := bS_lt hS
  hd := dS_lt hS
  he := eS_lt hS

/-- **Existence of the HNF basis.** The HNF built from `S` spans `S`. -/
theorem lattice_ofSubgroup : (ofSubgroup hS).lattice = S := by
  set H := ofSubgroup hS
  apply le_antisymm
  · exact H.lattice_le (col0S_mem hS) (col1S_mem hS) (fS_spec hS).2
  · intro x hx
    obtain ⟨⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩, hr⟩ := H.exists_boxPt x
    have hrS : H.boxPt (⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩) ∈ S := by
      have := S.sub_mem hx (H.lattice_le (col0S_mem hS) (col1S_mem hS) (fS_spec hS).2 hr)
      rwa [sub_sub_cancel] at this
    simp only [boxPt] at hrS
    -- minimality of `a`, `c`, `f` forces the box point to be `0`
    have e0 : r0 = 0 := by
      by_contra h
      exact Nat.find_min (exists_a hS) (show r0 < aS hS from hr0)
        ⟨Nat.pos_of_ne_zero h, _, _, hrS⟩
    subst e0
    have e1 : r1 = 0 := by
      by_contra h
      exact Nat.find_min (exists_c hS) (show r1 < cS hS from hr1)
        ⟨Nat.pos_of_ne_zero h, _, by simpa using hrS⟩
    subst e1
    have e2 : r2 = 0 := by
      by_contra h
      exact Nat.find_min (exists_f hS) (show r2 < fS hS from hr2)
        ⟨Nat.pos_of_ne_zero h, by simpa using hrS⟩
    subst e2
    have : H.boxPt (⟨0, hr0⟩, ⟨0, hr1⟩, ⟨0, hr2⟩) = 0 := by
      ext i; fin_cases i <;> rfl
    simpa [this] using hr

end Existence

/-! ### The bijection -/

/-- **Section II.1 / Appendix (HNF).** HNFs of determinant `n` are in bijection with
the superlattices of `ℤ³` of index `n`. The paper states this without proof. -/
noncomputable def equivSuperlattice (n : ℕ) (hn : n ≠ 0) :
    {H : HNF // H.det = n} ≃ {S : AddSubgroup Z3 // S.index = n} where
  toFun H := ⟨H.1.lattice, H.1.index_lattice.trans H.2⟩
  invFun S := ⟨ofSubgroup (show S.1.index ≠ 0 by rw [S.2]; exact hn), by
    rw [← index_lattice, lattice_ofSubgroup, S.2]⟩
  left_inv H := Subtype.ext (lattice_injective (lattice_ofSubgroup _))
  right_inv S := Subtype.ext (lattice_ofSubgroup _)

end HNF

end DerivativeStructures
