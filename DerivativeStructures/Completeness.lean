import DerivativeStructures.Labelings

/-!
# Completeness of the enumeration (Sections II.2–II.3.6)

The paper says its method is "formally complete". It produces every derivative
structure exactly once up to symmetry, but it gives no proof. This file proves it.

**Derivative structure.** Let `L` be the parent lattice, an abelian group. A derivative
structure of index `n` is a labeling `ℓ : L → K` whose full group of translational
periods, `periods ℓ`, has index `n`. Its primitive cell then has exactly `n` sites.

**Symmetry.** `Sym L K` is the group of maps `x ↦ r x + t` combined with a label
permutation `π`. Two structures are equivalent when an element of a chosen subgroup
`Γ ≤ Sym L K` carries one to the other. For the paper, `Γ` is the parent space group
(`r` in the point group) times the allowed label exchanges (`paperGroup`). The theorems
here hold for every subgroup `Γ`.

**The algorithm in the paper:**
1. List the superlattices of index `n`, one per point-group orbit (§II.1–II.2).
2. For each one, list the labelings of `G = L/S` (§II.3.1).
3. Discard super-periodic labelings (§II.3.5).
4. Identify labelings that differ by a translation of `G` (§II.3.3), a label exchange
   (§II.3.4), or a rotation that fixes the superlattice, acting on `G` by Eq. (3)
   (§II.3.6).

**What we prove:**
* `orbitFibration`: a general fact about orbits. For an equivariant map `f : X → Y`,
  orbits on `X` correspond to pairs (an orbit `[y]` on `Y`, an orbit of the stabilizer
  of `y` on the fiber over `y`).
* `classification`: applied to `ℓ ↦ periods ℓ`, Γ-classes of derivative structures
  correspond to pairs (a Γ-class of superlattices `S`, a class of *primitive*
  labelings of `G = L/S` under the stabilizer of `S`).
* `smul_primLabeling`: the stabilizer acts on labelings of `G` by
  `φ ↦ π ∘ φ ∘ (q ↦ r̄⁻¹ (q - [t]))`. This is exactly a `G`-translation, the rotation
  `r̄` induced on `G` (Eq. (3)), and a label permutation, the three reductions of
  §II.3.3, §II.3.4 and §II.3.6.

So the algorithm's output (one superlattice per orbit, then one labeling per orbit of
the induced action) is in bijection with the equivalence classes of derivative
structures: it is complete and has no duplicates.
-/

namespace DerivativeStructures

open MulAction

/-! ### A general fact: orbits of an equivariant map -/

section Fibration

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (f : X →[G] Y)

/-- The fiber of `f` over `y`. -/
abbrev Fiber (y : Y) := {x : X // f x = y}

instance (y : Y) : MulAction (stabilizer G y) (Fiber f y) where
  smul g x := ⟨(g : G) • x.1, by rw [MulActionHom.map_smul, x.2]; exact g.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul (g : G) (h : G) x.1)

lemma Fiber.smul_val {y : Y} (g : stabilizer G y) (x : Fiber f y) :
    (g • x).1 = (g : G) • x.1 := rfl

/-- Pairs (orbit `[y]`, stabilizer-orbit in the fiber over the representative of `[y]`). -/
abbrev FiberedOrbits :=
  Σ q : Quotient (orbitRel G Y), Quotient (orbitRel (stabilizer G q.out) (Fiber f q.out))

/-- Forget the fiber: a stabilizer-orbit in a fiber determines a `G`-orbit. -/
noncomputable def FiberedOrbits.toOrbit : FiberedOrbits f → Quotient (orbitRel G X) := fun p =>
  Quotient.lift (fun x : Fiber f p.1.out => (Quotient.mk (orbitRel G X) x.1))
    (fun a b hab => by
      obtain ⟨g, rfl⟩ := hab
      exact Quotient.sound ⟨(g : G), rfl⟩) p.2

lemma FiberedOrbits.toOrbit_injective : Function.Injective (FiberedOrbits.toOrbit f) := by
  rintro ⟨q, c⟩ ⟨q', c'⟩ h
  induction c using Quotient.inductionOn with | h x => ?_
  induction c' using Quotient.inductionOn with | h x' => ?_
  obtain ⟨g, hg⟩ : x.1 ∈ orbit G x'.1 := Quotient.exact h
  replace hg : g • x'.1 = x.1 := hg
  -- `g • x' = x`, hence `g • q'.out = q.out`, so `q = q'`
  have hy : g • q'.out = q.out := by rw [← x'.2, ← MulActionHom.map_smul, hg, x.2]
  have hq : q = q' := by
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    exact Quotient.sound ⟨g, hy⟩
  subst hq
  -- now `g` stabilizes `q.out`, and carries `x'` to `x` inside the fiber
  have hstab : g ∈ stabilizer G q.out := by rw [mem_stabilizer_iff]; exact hy
  refine congrArg (Sigma.mk q) (Quotient.sound ⟨⟨g, hstab⟩, Subtype.ext hg⟩)

lemma FiberedOrbits.toOrbit_surjective : Function.Surjective (FiberedOrbits.toOrbit f) := by
  intro c
  induction c using Quotient.inductionOn with | h x => ?_
  set q : Quotient (orbitRel G Y) := Quotient.mk _ (f x)
  -- the representative `q.out` is a translate `g • f x`
  obtain ⟨g, hg⟩ : q.out ∈ orbit G (f x) := Quotient.mk_out' (s₁ := orbitRel G Y) (f x)
  replace hg : g • f x = q.out := hg
  refine ⟨⟨q, Quotient.mk _ ⟨g • x, by rw [MulActionHom.map_smul, hg]⟩⟩, ?_⟩
  show Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x
  exact Quotient.sound ⟨g, rfl⟩

/-- **Orbit fibration.** Orbits on `X` correspond to pairs (orbit `[y]` on `Y`, orbit of
the stabilizer of `y` on the fiber over `y`). -/
noncomputable def orbitFibration : Quotient (orbitRel G X) ≃ FiberedOrbits f :=
  (Equiv.ofBijective _ ⟨FiberedOrbits.toOrbit_injective f,
    FiberedOrbits.toOrbit_surjective f⟩).symm

end Fibration

/-! ### The symmetry group: affine maps of the lattice with label permutations -/

variable (L K : Type*) [AddCommGroup L]

/-- A symmetry `x ↦ r x + t` of the parent lattice, together with a permutation `π` of
the labels. -/
@[ext]
structure Sym where
  r : L ≃+ L
  t : L
  π : Equiv.Perm K

variable {L K}

namespace Sym

instance : Mul (Sym L K) := ⟨fun g h => ⟨h.r.trans g.r, g.r h.t + g.t, h.π.trans g.π⟩⟩
instance : One (Sym L K) := ⟨⟨AddEquiv.refl L, 0, Equiv.refl K⟩⟩
instance : Inv (Sym L K) := ⟨fun g => ⟨g.r.symm, -g.r.symm g.t, g.π.symm⟩⟩

@[simp] lemma mul_r (g h : Sym L K) : (g * h).r = h.r.trans g.r := rfl
@[simp] lemma mul_t (g h : Sym L K) : (g * h).t = g.r h.t + g.t := rfl
@[simp] lemma mul_π (g h : Sym L K) : (g * h).π = h.π.trans g.π := rfl
@[simp] lemma one_r : (1 : Sym L K).r = AddEquiv.refl L := rfl
@[simp] lemma one_t : (1 : Sym L K).t = 0 := rfl
@[simp] lemma one_π : (1 : Sym L K).π = Equiv.refl K := rfl
@[simp] lemma inv_r (g : Sym L K) : g⁻¹.r = g.r.symm := rfl
@[simp] lemma inv_t (g : Sym L K) : g⁻¹.t = -g.r.symm g.t := rfl
@[simp] lemma inv_π (g : Sym L K) : g⁻¹.π = g.π.symm := rfl

instance : Group (Sym L K) := Group.ofLeftAxioms
  (fun a b c => Sym.ext (AddEquiv.ext fun _ => rfl) (by simp [map_add, add_assoc])
    (Equiv.ext fun _ => rfl))
  (fun a => Sym.ext (AddEquiv.ext fun _ => rfl) (by simp) (Equiv.ext fun _ => rfl))
  (fun a => Sym.ext (AddEquiv.ext fun x => by simp) (by simp) (Equiv.ext fun x => by simp))

end Sym

/-- The paper's symmetry group: the parent space group (point-group part in `R`, any
translation) times the allowed label permutations `Λ`. Take `Λ = ⊤` to identify
structures that differ by a label exchange (§II.3.4), or `Λ = ⊥` to keep labels distinct.
(Mathlib writes the group law of `AddAut L` additively, `e₁ + e₂ = e₂.trans e₁`, so the
point group is an `AddSubgroup`.) -/
def paperGroup (R : AddSubgroup (AddAut L)) (Λ : Subgroup (Equiv.Perm K)) : Subgroup (Sym L K) where
  carrier := {g | (g.r : AddAut L) ∈ R ∧ g.π ∈ Λ}
  mul_mem' hg hh := ⟨R.add_mem hg.1 hh.1, Λ.mul_mem hg.2 hh.2⟩
  one_mem' := ⟨R.zero_mem, Λ.one_mem⟩
  inv_mem' hg := ⟨R.neg_mem hg.1, Λ.inv_mem hg.2⟩

/-! ### Actions on crystals and on superlattices -/

/-- A labeled crystal: a label at every site of the parent lattice. -/
abbrev Crystal (L K : Type*) := L → K

instance : MulAction (Sym L K) (Crystal L K) where
  smul g ℓ := fun y => g.π (ℓ (g.r.symm (y - g.t)))
  one_smul ℓ := funext fun y => by simp [HSMul.hSMul]
  mul_smul g h ℓ := funext fun y => by
    show g.π (h.π (ℓ ((h.r.trans g.r).symm (y - (g.r h.t + g.t))))) =
      g.π (h.π (ℓ (h.r.symm (g.r.symm (y - g.t) - h.t))))
    rw [AddEquiv.symm_trans_apply, show y - (g.r h.t + g.t) = (y - g.t) - g.r h.t by abel,
      map_sub, AddEquiv.symm_apply_apply]

lemma smul_crystal_apply (g : Sym L K) (ℓ : Crystal L K) (y : L) :
    (g • ℓ) y = g.π (ℓ (g.r.symm (y - g.t))) := rfl

/-- Symmetries act on sublattices through their rotation part. -/
instance : MulAction (Sym L K) (AddSubgroup L) where
  smul g S := S.map (g.r : L →+ L)
  one_smul S := SetLike.ext fun x => by
    show x ∈ S.map ((AddEquiv.refl L : L ≃+ L) : L →+ L) ↔ x ∈ S
    simp
  mul_smul g h S := SetLike.ext fun x => by
    show x ∈ S.map ((h.r.trans g.r : L ≃+ L) : L →+ L) ↔
      x ∈ (S.map (h.r : L →+ L)).map (g.r : L →+ L)
    simp

lemma mem_smul_sublattice {g : Sym L K} {S : AddSubgroup L} {x : L} :
    x ∈ g • S ↔ g.r.symm x ∈ S := AddSubgroup.mem_map_equiv

lemma index_smul (g : Sym L K) (S : AddSubgroup L) : (g • S).index = S.index :=
  AddSubgroup.index_map_equiv S g.r

lemma mem_periods {ℓ : L → K} {t : L} : t ∈ periods ℓ ↔ ∀ x, ℓ (x + t) = ℓ x := funext_iff

/-- **Equivariance.** The periods of a transformed structure are the rotated periods. -/
theorem periods_smul (g : Sym L K) (ℓ : Crystal L K) :
    periods (g • ℓ : Crystal L K) = g • periods ℓ := by
  ext s
  rw [mem_smul_sublattice, mem_periods, mem_periods]
  simp only [smul_crystal_apply, g.π.injective.eq_iff]
  constructor
  · intro h x
    have := h (g.r x + g.t)
    rwa [show g.r x + g.t + s - g.t = g.r x + s by abel, add_sub_cancel_right, map_add,
      AddEquiv.symm_apply_apply] at this
  · intro h y
    rw [show y + s - g.t = (y - g.t) + s by abel, map_add, h]

/-! ### Derivative structures and the classification theorem -/

variable (L K) in
/-- **Derivative structures of index `n`.** Labelings whose full period group has index
`n`, so their primitive cell has exactly `n` sites. -/
abbrev DStruct (n : ℕ) := {ℓ : Crystal L K // (periods ℓ).index = n}

variable (L) in
/-- Superlattices of index `n`. -/
abbrev Superlattice (n : ℕ) := {S : AddSubgroup L // S.index = n}

variable {n : ℕ}

instance : MulAction (Sym L K) (DStruct L K n) where
  smul g x := ⟨g • x.1, by rw [periods_smul, index_smul]; exact x.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

instance : MulAction (Sym L K) (Superlattice L n) where
  smul g S := ⟨g • S.1, by rw [index_smul]; exact S.2⟩
  one_smul S := Subtype.ext (one_smul (Sym L K) S.1)
  mul_smul g h S := Subtype.ext (mul_smul g h S.1)

variable (Γ : Subgroup (Sym L K))

variable (n) in
/-- The period lattice of a derivative structure, as a `Γ`-equivariant map. -/
def periodsHom : DStruct L K n →[Γ] Superlattice L n where
  toFun x := ⟨periods x.1, x.2⟩
  map_smul' g x := Subtype.ext (periods_smul (g : Sym L K) x.1)

/-- Two superlattices are `Γ`-equivalent iff a rotation part of `Γ` maps one onto the
other (§II.2). -/
lemma superlattice_equiv_iff (S S' : Superlattice L n) :
    S' ∈ orbit Γ S ↔ ∃ g ∈ Γ, S'.1 = S.1.map (g.r : L →+ L) := by
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
  · rintro ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, Subtype.ext h.symm⟩

variable (n) in
/-- **Classification of derivative structures.** `Γ`-classes of derivative structures of
index `n` correspond to pairs (a `Γ`-class of index-`n` superlattices, a class of
structures with exactly that period lattice under the stabilizer of the lattice). -/
noncomputable def classification :
    Quotient (orbitRel Γ (DStruct L K n)) ≃ FiberedOrbits (periodsHom (K := K) n Γ) :=
  orbitFibration _

/-! ### The fiber: primitive labelings of `G = L/S` -/

variable (K) in
/-- Labelings of `G = L/S` that are not fixed by any nonzero translation of `G`, i.e.
that are not super-periodic (§II.3.5). -/
def PrimLabeling (S : AddSubgroup L) :=
  {φ : Labeling (L ⧸ S) K // ∀ g : L ⧸ S, g +ᵥ φ = φ → g = 0}

/-- **The fiber over `S` is the set of primitive labelings of `L/S`.** -/
def fiberEquiv (S : Superlattice L n) :
    Fiber (periodsHom (K := K) n Γ) S ≃ PrimLabeling K S.1 where
  toFun x :=
    have hper : periods x.1.1 = S.1 := congrArg Subtype.val x.2
    ⟨induced S.1 ⟨x.1.1, (isPeriodic_iff_le _ _).2 hper.ge⟩, fun g hg => by
      induction g using QuotientAddGroup.induction_on with
      | H t =>
        rw [QuotientAddGroup.eq_zero_iff, ← hper]
        exact funext fun y => by
          simpa [vadd_apply, ← QuotientAddGroup.mk_add] using congrFun hg (y : L ⧸ S.1)⟩
  invFun φ :=
    have hper : periods (fun x : L => φ.1 x) = S.1 := by
      apply le_antisymm
      · intro t ht
        rw [← QuotientAddGroup.eq_zero_iff]
        refine φ.2 _ (funext fun q => ?_)
        induction q using QuotientAddGroup.induction_on with
        | H y => simpa [vadd_apply] using congrFun ht y
      · intro s hs
        exact funext fun y => by
          simp [(QuotientAddGroup.eq_zero_iff s).2 hs]
    ⟨⟨fun x => φ.1 x, by rw [hper]; exact S.2⟩, Subtype.ext hper⟩
  left_inv x := rfl
  right_inv φ := Subtype.ext <| funext fun q => by
    induction q using QuotientAddGroup.induction_on; rfl

/-! ### The induced action on `G`-labelings: translation, Eq. (3) rotation, exchange -/

section Induced

variable {Γ} {S : Superlattice L n}

/-- A symmetry that stabilizes `S` has its rotation mapping `S` onto `S`. -/
lemma map_eq_of_mem_stabilizer (γ : stabilizer Γ S) :
    S.1.map (((γ : Γ) : Sym L K).r : L →+ L) = S.1 :=
  congrArg Subtype.val (mem_stabilizer_iff.1 γ.2)

/-- The automorphism `r̄` of `G = L/S` induced by the rotation part of `γ`. This is the
map that Eq. (3) writes in Smith-normal-form coordinates (see `SNF.lean`). -/
noncomputable def rotQuot (γ : stabilizer Γ S) : L ⧸ S.1 ≃+ L ⧸ S.1 :=
  QuotientAddGroup.congr S.1 S.1 ((γ : Γ) : Sym L K).r (map_eq_of_mem_stabilizer γ)

lemma rotQuot_symm_mk (γ : stabilizer Γ S) (x : L) :
    (rotQuot γ).symm (x : L ⧸ S.1) = ((((γ : Γ) : Sym L K).r.symm x : L) : L ⧸ S.1) := by
  rw [AddEquiv.symm_apply_eq]
  show _ = (((((γ : Γ) : Sym L K).r (((γ : Γ) : Sym L K).r.symm x)) : L) : L ⧸ S.1)
  rw [AddEquiv.apply_symm_apply]

/-- The stabilizer of `S` acts on primitive labelings of `G` by transport along
`fiberEquiv`. `smul_primLabeling` computes this action explicitly. -/
noncomputable instance : MulAction (stabilizer Γ S) (PrimLabeling K S.1) :=
  (fiberEquiv Γ S).symm.mulAction (stabilizer Γ S)

/-- **The induced action, explicitly.** For `γ = (r, t, π)` in the stabilizer of `S`:
`(γ • φ)(q) = π (φ (r̄⁻¹ (q - [t])))`. This is a translation of `G` by `[t]` (§II.3.3),
the rotation `r̄` of `G` (§II.3.6, Eq. (3)), and the label permutation `π` (§II.3.4).
It is exactly the action under which the algorithm identifies labelings. -/
theorem smul_primLabeling (γ : stabilizer Γ S) (φ : PrimLabeling K S.1) (q : L ⧸ S.1) :
    (γ • φ).1 q = ((γ : Γ) : Sym L K).π (φ.1 ((rotQuot γ).symm (q - (((γ : Γ) : Sym L K).t)))) := by
  induction q using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_sub, rotQuot_symm_mk]
    rfl

/-- The transported action matches the action on fibers. -/
lemma fiberEquiv_smul (γ : stabilizer Γ S) (x : Fiber (periodsHom (K := K) n Γ) S) :
    fiberEquiv Γ S (γ • x) = γ • fiberEquiv Γ S x := by
  show _ = fiberEquiv Γ S (γ • (fiberEquiv Γ S).symm (fiberEquiv Γ S x))
  rw [Equiv.symm_apply_apply]

end Induced

/-! ### The stabilizer for the paper's group

For `Γ = paperGroup R Λ`, an element `(r, t, π)` stabilizes `S` exactly when `r` maps `S`
onto `S`. The translation `t` and the label permutation `π ∈ Λ` are unconstrained. So the
stabilizer is generated by the three kinds of operation the paper uses: all translations
(§II.3.3), all allowed label exchanges (§II.3.4), and the point-group rotations that fix
the superlattice (§II.3.6). -/

lemma mem_stabilizer_paperGroup (R : AddSubgroup (AddAut L)) (Λ : Subgroup (Equiv.Perm K))
    (S : Superlattice L n) (g : paperGroup R Λ) :
    g ∈ stabilizer (paperGroup R Λ) S ↔ S.1.map ((g : Sym L K).r : L →+ L) = S.1 := by
  rw [mem_stabilizer_iff]; exact Subtype.ext_iff

/-- Every translation of the parent lattice stabilizes every superlattice. -/
lemma translation_mem_stabilizer (R : AddSubgroup (AddAut L)) (Λ : Subgroup (Equiv.Perm K))
    (S : Superlattice L n) (t : L) :
    (⟨⟨AddEquiv.refl L, t, Equiv.refl K⟩, R.zero_mem, Λ.one_mem⟩ : paperGroup R Λ) ∈
      stabilizer (paperGroup R Λ) S := by
  rw [mem_stabilizer_paperGroup]
  exact SetLike.ext fun x => by simp

/-- Every allowed label permutation stabilizes every superlattice. -/
lemma labelPerm_mem_stabilizer (R : AddSubgroup (AddAut L)) (Λ : Subgroup (Equiv.Perm K))
    (S : Superlattice L n) (π : Equiv.Perm K) (hπ : π ∈ Λ) :
    (⟨⟨AddEquiv.refl L, 0, π⟩, R.zero_mem, hπ⟩ : paperGroup R Λ) ∈
      stabilizer (paperGroup R Λ) S := by
  rw [mem_stabilizer_paperGroup]
  exact SetLike.ext fun x => by simp

/-- Orbits are preserved by an equivariant bijection. -/
def orbitsCongr {M α β : Type*} [Group M] [MulAction M α] [MulAction M β] (e : α ≃ β)
    (he : ∀ (m : M) a, e (m • a) = m • e a) :
    Quotient (orbitRel M α) ≃ Quotient (orbitRel M β) :=
  Quotient.congr e fun a b => by
    simp only [orbitRel_apply, mem_orbit_iff]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← he, hm]⟩,
      fun ⟨m, hm⟩ => ⟨m, e.injective (by rw [he, hm])⟩⟩

variable (n) in
/-- **Completeness and non-redundancy of the enumeration.** The `Γ`-classes of derivative
structures of index `n` are in bijection with pairs
* a `Γ`-class of superlattices of index `n`, with a chosen representative `S`
  (§II.1–II.2), and
* an orbit of primitive labelings of `G = L/S` (§II.3.5) under the stabilizer of `S`,
  acting by translation, the induced rotation and label permutation
  (`smul_primLabeling`; §II.3.3, §II.3.4, §II.3.6).

This is the output of the paper's algorithm, so the algorithm lists every derivative
structure exactly once. -/
noncomputable def completeness :
    Quotient (orbitRel Γ (DStruct L K n)) ≃
      Σ q : Quotient (orbitRel Γ (Superlattice L n)),
        Quotient (orbitRel (stabilizer Γ q.out) (PrimLabeling K q.out.1)) :=
  (classification n Γ).trans
    (Equiv.sigmaCongrRight fun q => orbitsCongr (fiberEquiv Γ q.out) (fiberEquiv_smul))

end DerivativeStructures
