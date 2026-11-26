import Mathlib

/-!
# Sections II.3.2–II.3.5: labelings live on the quotient group

The paper's main idea is to stop working with the geometry of the superlattice and
compute inside `G = L/S` instead. It states these principles informally:

* a labeling of `L` that is periodic with respect to `S` is the same as a labeling of `G`
  (II.3.2);
* translating the crystal by `t ∈ L` acts on that labeling as the group element `[t] ∈ G`,
  so translation duplicates are exactly `G`-orbits (II.3.3);
* a labeling is *super-periodic* (it really belongs to a smaller cell) exactly when a
  nonzero element of `G` fixes it (II.3.5).

All three are proved here for an arbitrary abelian group `L`, any subgroup `S` and any
label type `K`.
-/

namespace DerivativeStructures

variable {L : Type*} [AddCommGroup L] (S : AddSubgroup L) {K : Type*}

/-- Translation of a labeling by `t`: the label at `x` becomes the old label at `x + t`. -/
def shift {A : Type*} [AddCommGroup A] (t : A) (ℓ : A → K) : A → K := fun x => ℓ (x + t)

@[simp] lemma shift_apply {A : Type*} [AddCommGroup A] (t : A) (ℓ : A → K) (x : A) :
    shift t ℓ x = ℓ (x + t) := rfl

/-- A labeling of the parent lattice that repeats with period `S`. -/
def IsPeriodic (ℓ : L → K) : Prop := ∀ x, ∀ s ∈ S, ℓ (x + s) = ℓ x

/-! ### II.3.2: periodic labelings are labelings of `G = L/S` -/

/-- The labeling of `G = L/S` induced by a periodic labeling of `L`. -/
def toQuotient (ℓ : {ℓ : L → K // IsPeriodic S ℓ}) : L ⧸ S → K :=
  Quotient.lift ℓ.1 fun x y hxy => by
    have : -x + y ∈ S := QuotientAddGroup.leftRel_apply.1 hxy
    rw [← ℓ.2 x _ this, add_neg_cancel_left]

@[simp] lemma toQuotient_mk (ℓ : {ℓ : L → K // IsPeriodic S ℓ}) (x : L) :
    toQuotient S ℓ (x : L ⧸ S) = ℓ.1 x := rfl

/-- **II.3.2.** `S`-periodic labelings of `L` are the same as labelings of `L/S`. -/
def periodicEquiv : {ℓ : L → K // IsPeriodic S ℓ} ≃ (L ⧸ S → K) where
  toFun := toQuotient S
  invFun φ := ⟨fun x => φ x, fun x s hs => by
    simp only [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff s).2 hs, add_zero]⟩
  left_inv _ := rfl
  right_inv φ := funext fun q => by
    induction q using QuotientAddGroup.induction_on; rfl

/-! ### II.3.3: translation duplicates are `G`-orbits -/

/-- Labelings of a group `G`, with `G` acting by translation. -/
def Labeling (G K : Type*) := G → K

instance {G K : Type*} [AddCommGroup G] : AddAction G (Labeling G K) where
  vadd g φ := shift g φ
  zero_vadd φ := funext fun x => show φ (x + 0) = φ x by rw [add_zero]
  add_vadd g h φ := funext fun x => show φ (x + (g + h)) = φ (x + g + h) by rw [add_assoc]

/-- The labeling of `G = L/S` induced by a periodic labeling, seen as an element of
`Labeling G K` so that `G` acts on it by translation. -/
def induced (ℓ : {ℓ : L → K // IsPeriodic S ℓ}) : Labeling (L ⧸ S) K := toQuotient S ℓ

@[simp] lemma induced_mk (ℓ : {ℓ : L → K // IsPeriodic S ℓ}) (x : L) :
    induced S ℓ (x : L ⧸ S) = ℓ.1 x := rfl

lemma vadd_apply {G K : Type*} [AddCommGroup G] (g : G) (φ : Labeling G K) (x : G) :
    (g +ᵥ φ) x = φ (x + g) := rfl

/-- **II.3.3.** Two periodic labelings are translates of each other in the crystal
iff the induced labelings of `G` lie in the same `G`-orbit. -/
theorem translate_iff_orbit (ℓ ℓ' : {ℓ : L → K // IsPeriodic S ℓ}) :
    (∃ t : L, shift t ℓ.1 = ℓ'.1) ↔
      induced S ℓ' ∈ AddAction.orbit (L ⧸ S) (induced S ℓ) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(t : L ⧸ S), funext fun q => ?_⟩
    induction q using QuotientAddGroup.induction_on with
    | H x => simp [vadd_apply, ← ht, ← QuotientAddGroup.mk_add]
  · rintro ⟨g, hg⟩
    induction g using QuotientAddGroup.induction_on with
    | H t =>
      refine ⟨t, funext fun x => ?_⟩
      have := congrFun hg (x : L ⧸ S)
      simpa [vadd_apply, ← QuotientAddGroup.mk_add] using this

/-! ### II.3.5: super-periodic labelings -/

/-- The translations that leave a labeling unchanged. -/
def periods (ℓ : L → K) : AddSubgroup L where
  carrier := {t | shift t ℓ = ℓ}
  zero_mem' := funext fun x => by simp
  add_mem' {s t} hs ht := funext fun x => by
    have hs := congrFun hs; have ht := congrFun ht
    simp only [shift_apply] at hs ht ⊢
    rw [← add_assoc, ht, hs]
  neg_mem' {t} ht := funext fun x => by
    have := congrFun ht (x + -t)
    simp only [shift_apply, neg_add_cancel_right] at this ⊢
    exact this.symm

lemma isPeriodic_iff_le (ℓ : L → K) : IsPeriodic S ℓ ↔ S ≤ periods ℓ :=
  ⟨fun h s hs => funext fun x => h x s hs, fun h x _ hs => congrFun (h hs) x⟩

/-- A periodic labeling is *super-periodic* when it has more periods than `S`. Then it
is the labeling of a strictly smaller cell (`periods_index_lt`). -/
def IsSuperPeriodic (ℓ : L → K) : Prop := S < periods ℓ

/-- **II.3.5.** A periodic labeling is super-periodic iff a nonzero element of `G` fixes
the induced labeling of `G`. This is the paper's test for non-primitive structures. -/
theorem superPeriodic_iff (ℓ : {ℓ : L → K // IsPeriodic S ℓ}) :
    IsSuperPeriodic S ℓ.1 ↔
      ∃ g : L ⧸ S, g ≠ 0 ∧ g +ᵥ induced S ℓ = induced S ℓ := by
  have hle := (isPeriodic_iff_le S ℓ.1).1 ℓ.2
  -- `[t]` fixes the induced labeling iff `t` is a period
  have key : ∀ t : L, ((t : L ⧸ S) +ᵥ induced S ℓ = induced S ℓ) ↔ t ∈ periods ℓ.1 := by
    intro t
    constructor
    · intro h
      exact funext fun x => by
        simpa [vadd_apply, ← QuotientAddGroup.mk_add] using congrFun h (x : L ⧸ S)
    · intro h
      funext q
      induction q using QuotientAddGroup.induction_on with
      | H x => simpa [vadd_apply, ← QuotientAddGroup.mk_add] using congrFun h x
  constructor
  · intro hlt
    obtain ⟨t, ht, htS⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨t, fun h0 => htS ((QuotientAddGroup.eq_zero_iff t).1 h0), (key t).2 ht⟩
  · rintro ⟨g, hg0, hg⟩
    induction g using QuotientAddGroup.induction_on with
    | H t =>
      refine lt_of_le_of_ne hle fun hEq => hg0 ?_
      rw [QuotientAddGroup.eq_zero_iff, hEq]
      exact (key t).1 hg

/-- A super-periodic labeling is periodic for a superlattice of strictly smaller index,
so it duplicates a structure already listed at a smaller cell size. -/
theorem periods_index_lt {ℓ : L → K} (hS : S.index ≠ 0) (h : IsSuperPeriodic S ℓ) :
    (periods ℓ).index < S.index := by
  have : S.FiniteIndex := ⟨hS⟩
  exact AddSubgroup.index_strictAnti h

/-! ### The paper's 1D example: `L = ℤ`, `S = 4ℤ`, `G = ℤ/4` -/

/-- Labelings of `ℤ/4` by `{a, b} = Fin 2`, written as strings. -/
def abab : Labeling (ZMod 4) (Fin 2) := ![0, 1, 0, 1]
def aaab : Labeling (ZMod 4) (Fin 2) := ![0, 0, 0, 1]
def abaa : Labeling (ZMod 4) (Fin 2) := ![0, 1, 0, 0]

/-- `abab` is fixed by the translation `2 ∈ ℤ/4`, so it is super-periodic: it is the
index-2 structure `ab` again. -/
example : (2 : ZMod 4) +ᵥ abab = abab := by
  funext x; fin_cases x <;> rfl

/-- `aaab` and `abaa` (the paper's `(2,0,3,1)` shift) lie in one translation orbit. -/
example : (2 : ZMod 4) +ᵥ aaab = abaa := by
  funext x; fin_cases x <;> rfl

end DerivativeStructures
