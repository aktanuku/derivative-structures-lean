import DerivativeStructures.HNF

/-!
# Eq. (2): the number of superlattices of index `n`

The paper counts the HNFs of determinant `n` as `∑_{d ∣ n} d·σ(d)`, which is OEIS A001001
(1, 7, 13, 35, 31, 91, …). We prove this count, and with `HNF.equivSuperlattice` it is
also the number of index-`n` superlattices of *any* 3D parent lattice.

Proof: an HNF with diagonal `(a, c, f)` has `c` choices of `b` and `f` choices each of `d`
and `e`, so the count is `∑_{acf = n} c·f²`. Group by `m = c·f`:
`∑_{m ∣ n} ∑_{f ∣ m} (m/f)·f² = ∑_{m ∣ n} m·∑_{f ∣ m} f = ∑_{m ∣ n} m·σ(m)`.
-/

namespace DerivativeStructures

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Diagonals `(a, c, f)` with `a·c·f = n`. -/
def diagonals (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter fun t => t.1 * t.2.1 * t.2.2 = n

lemma mem_diagonals {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ diagonals n ↔ t.1 * t.2.1 * t.2.2 = n ∧ n ≠ 0 := by
  obtain ⟨a, c, f⟩ := t
  simp only [diagonals, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨-, h⟩, -, -⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩
    subst h'
    exact ⟨⟨⟨⟨c * f, by ring⟩, h⟩, ⟨⟨a * f, by ring⟩, h⟩, ⟨⟨a * c, by ring⟩, h⟩⟩, rfl⟩

/-- An HNF of determinant `n` is a diagonal together with the three free off-diagonal
entries `b ∈ [0,c)`, `d ∈ [0,f)` and `e ∈ [0,f)`. -/
def hnfEquiv (n : ℕ) :
    {H : HNF // H.det = n} ≃ Σ t : diagonals n, Fin t.1.2.1 × Fin t.1.2.2 × Fin t.1.2.2 where
  toFun H := ⟨⟨(H.1.a, H.1.c, H.1.f), mem_diagonals.2 ⟨H.2, by
      rw [← H.2]; exact (Nat.mul_pos (Nat.mul_pos H.1.ha H.1.c_pos) H.1.f_pos).ne'⟩⟩,
    (⟨H.1.b, H.1.hb⟩, ⟨H.1.d, H.1.hd⟩, ⟨H.1.e, H.1.he⟩)⟩
  invFun x :=
    ⟨{ a := x.1.1.1, b := x.2.1, c := x.1.1.2.1, d := x.2.2.1, e := x.2.2.2,
       f := x.1.1.2.2
       ha := by
         obtain ⟨h, hn⟩ := mem_diagonals.1 x.1.2
         exact Nat.pos_of_ne_zero fun h0 => hn (by rw [← h, h0]; simp)
       hb := x.2.1.2, hd := x.2.2.1.2, he := x.2.2.2.2 },
     (mem_diagonals.1 x.1.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype {H : HNF // H.det = n} := Fintype.ofEquiv _ (hnfEquiv n).symm

lemma card_hnf_eq_sum (n : ℕ) :
    Nat.card {H : HNF // H.det = n} = ∑ t ∈ diagonals n, t.2.1 * t.2.2 * t.2.2 := by
  rw [Nat.card_congr (hnfEquiv n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_coe_sort (diagonals n) fun t => t.2.1 * (t.2.2 * t.2.2)]
  simp only [mul_assoc]

/-- `∑_{c·f = m} c·f² = m·σ(m)`. -/
lemma sum_antidiagonal_eq (m : ℕ) :
    ∑ p ∈ m.divisorsAntidiagonal, p.1 * p.2 * p.2 = m * σ 1 m := by
  rw [Nat.sum_divisorsAntidiagonal' (fun c f => c * f * f), sigma_one_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hf)]

/-- **Eq. (2).** The number of 3×3 HNFs of determinant `n` is `∑_{d ∣ n} d·σ(d)`. -/
theorem card_hnf (n : ℕ) :
    Nat.card {H : HNF // H.det = n} = ∑ d ∈ n.divisors, d * σ 1 d := by
  rw [card_hnf_eq_sum]
  -- regroup the triples `(a, c, f)` as `((a, c·f), (c, f))`
  have hsum : ∑ t ∈ diagonals n, t.2.1 * t.2.2 * t.2.2 =
      ∑ x ∈ n.divisorsAntidiagonal.sigma (fun p => p.2.divisorsAntidiagonal),
        x.2.1 * x.2.2 * x.2.2 := by
    refine Finset.sum_nbij' (fun t => ⟨(t.1, t.2.1 * t.2.2), (t.2.1, t.2.2)⟩)
      (fun x => (x.1.1, x.2.1, x.2.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, c, f⟩ ht
      obtain ⟨h, hn⟩ := mem_diagonals.1 ht
      have hcf : c * f ≠ 0 := fun h0 => hn (by rw [← h, mul_assoc, h0, mul_zero])
      rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨by rw [← h]; ring, hn⟩, rfl, hcf⟩
    · rintro ⟨⟨a, m⟩, ⟨c, f⟩⟩ hx
      simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨⟨h1, hn⟩, h2, -⟩ := hx
      exact mem_diagonals.2 ⟨by rw [mul_assoc, h2, h1], hn⟩
    · intro t _; rfl
    · rintro ⟨⟨a, m⟩, ⟨c, f⟩⟩ hx
      simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨-, h2, -⟩ := hx
      subst h2; rfl
  rw [hsum, Finset.sum_sigma, Nat.sum_divisorsAntidiagonal' (fun _ m =>
    ∑ p ∈ m.divisorsAntidiagonal, p.1 * p.2 * p.2)]
  exact Finset.sum_congr rfl fun d _ => sum_antidiagonal_eq d

/-- **The same count for superlattices.** The number of superlattices of `ℤ³` of index
`n` is `∑_{d ∣ n} d·σ(d)`. It does not depend on the parent lattice. -/
theorem card_superlattices {n : ℕ} (hn : n ≠ 0) :
    Nat.card {S : AddSubgroup Z3 // S.index = n} = ∑ d ∈ n.divisors, d * σ 1 d := by
  rw [← Nat.card_congr (HNF.equivSuperlattice n hn), card_hnf]

/-! ### The paper's numbers (Table 3): 7, 13, 35, 31, 91 for `n = 2, …, 6` -/

example : ∑ d ∈ (2 : ℕ).divisors, d * σ 1 d = 7 := by decide
example : ∑ d ∈ (3 : ℕ).divisors, d * σ 1 d = 13 := by decide
example : ∑ d ∈ (4 : ℕ).divisors, d * σ 1 d = 35 := by decide
example : ∑ d ∈ (5 : ℕ).divisors, d * σ 1 d = 31 := by decide
example : ∑ d ∈ (6 : ℕ).divisors, d * σ 1 d = 91 := by decide
example : ∑ d ∈ (16 : ℕ).divisors, d * σ 1 d = 651 := by decide

end DerivativeStructures
