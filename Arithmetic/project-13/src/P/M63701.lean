module

public import P.M47342
import P.M24916
import P.M86432
import P.M26432

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961
namespace w272062
open w903466 v746865 w904492
variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w975951 (hp : IsCoprime p.1 p.2) :
    d.D (E.v565840.v892529 (v385319 p)) = ∑ j ∈ Finset.range (2 * E.w492462), -d.deg ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j)) := by
  have ne := v141600 ℚ hp
  have sum := d.w431786 (v001272.triv A) (w696187 E.tov999155 E.fin ne) (E.w093978 ne)
  simp only [d.w115126, d.w772610] at sum
  rw [Finset.sum_neg_distrib, ← w982506.w988747 _ fun a => d.deg ((E.v565840.v892529 (v385319 p)).step a)]
  exact sum

theorem w999721 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : v035323 E P) :
    dist (A.w420401 P (E.v565840.v892529 (v385319 p))) (E'.1.v565840.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462),
      w919496.v560712 (A.red P ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j))) ((E'.1.v565840.v892529 (p.1, p.2)).step (E.w492462 - j)) := by
  have ne : v385319 p ≠ 0 := v141600 ℚ hp
  have ne' := v141600 (w637941 P) hp
  have hx : w510657 (A.w420401 P (E.v565840.v892529 (v385319 p))) 1 E.w492462 := w103714 P (w438137.2 (E.w093978 ne))
  have hy : w510657 (E'.1.v565840.v892529 (p.1, p.2)) 1 E.w492462 := w438137.2 (w359437 E E' ▸ E'.1.w093978 ne')
  have mean : (A.w420401 P (E.v565840.v892529 (v385319 p))).v463997 = (E'.1.v565840.v892529 (p.1, p.2)).v463997 := by
    simp only [E.w818702 ne, E'.1.w818702 ne', E'.2.2.1, w194888]
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [w982506.w988747 _ fun a =>
    w919496.rel ((A.w420401 P (E.v565840.v892529 (v385319 p))).step a) ((E'.1.v565840.v892529 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact w919496.w387477 _ _

theorem w991492 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.w492462 * v538031 d E C₀ p) ≤ d.w387067 C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)
  have hh := w552000 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.w492462 + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.w492462 + 1))
  rw [v622112.w387067, v538031, v929462]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (w982506.w587268 E hR)
  have hR' : (1 : ℝ) ≤ E.w492462 := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.w492462) ≤ Real.log (2 * E.H * (E.w492462 + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have w328917 : 0 ≤ Real.log (2 * E.H * E.w492462) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.w492462) = L₀, Real.log (2 * E.H * (E.w492462 + 1)) = L,
    ht p = h at *
  generalize (E.w492462 : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem w694178 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (w868153 : d.w755707 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.v565840.v892529 (v385319 p)) ≤ d.w387067 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.w387067 C E p) ∧
      ∀ P (E' : v999155 (A.res P).M k), E.w540751 P E' →
        dist (A.w420401 P (E.v565840.v892529 (v385319 p))) (E'.v565840.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * err P := by
  choose! ε w286316 using fun j (hj : j ∈ Finset.range (2 * E.w492462)) => w517507 d E w868153 hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.w492462), f j ≤ v538031 d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.w492462), f j ≤ d.w387067 C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [w991492 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.w492462), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (w286316 j hj).nonneg P), fun s => ?_,
    fun P E' h => (w999721 E hp ⟨E', h⟩).trans ?_⟩
  · have w922021 := total fun j hj => (w286316 j hj).w572946
    rw [← w975951 d E hp] at w922021
    linarith [d.w285291 (w696187 E.tov999155 E.fin (show v385319 p ≠ 0 from v141600 ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (w286316 j hj).v812981 s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (w286316 j hj).w305471 P ⟨E', h⟩

end w272062
end w357961
