import P.M64888
import P.M18947

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040
open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w676810 : w386183 := by
  intro pl w097175 ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .w284828 (by fun_prop)
    ((w396559.v029958 (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).w896357
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb w164545 w155199 w373821 using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => w155199 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, w164545], by positivity, ?_⟩
  clear eA w164545 hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R w934459 hmo hgen hg h₀ h₁ hodd w775088 w985800 hR
  obtain ⟨S₀, w209012, w916552⟩ := w373821 s F hd b w934459.points
  have hν : ∀ l, ∃ κ : v190655 g J, R l < 2 * g - 2 → w308266 C X g l κ.ν κ.m ∧ κ.w159855 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, w632393⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν w934459 hmo hgen hg h₀ h₁ hodd w775088 w985800
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, v558972 l + v341924 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + v341924 F + 1) := by
    have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := w985800; simpa using h ∅
    have w223984 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => w155199 s) (Finset.mem_range.2 (by have := w934459.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.w285094 l).le).trans w209012
    have w501625 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + v341924 F + 1) :=
      mul_le_mul w223984 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce w373821
  intro v l t w573381 ht e
  have ha : w652623 v l := ⟨w573381, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := w097175.pole v s r b u
  obtain ⟨p2, w042049⟩ := p2 w573381 _ (P.prime l).ne_zero (hmo.fin v w573381 _ (P.prime l) (ha.v830823 (P.lt l)))
  have hn := P.w285094 l
  have hr := P.w194029 l
  have w595136 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.v815630 _).1 (by simpa using w448604 w573381 N₀.factorial)
  have hN := Real.log_nonpos w595136.le hN1
  have w221876 : 0 ≤ R l * v558972 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.w228776)) (mul_nonneg zero_le_three κ.w672183)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.w444202 l) := by
    rw [e, v185051.w444202, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.v585129 l) (P.v544855 l)), mul_comm]
  have all : v798554 v b u 1 ≤ t * (P.w444202 l + v558972 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.w444202 l + v558972 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.v544855 l), up, map_natCast (algebraMap F w687479)] at this
      rw [this, P.w676582]; congr 1; ring
    have := w042049 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have w617143 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have w020316 := mul_nonneg ht.le w221876
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log w595136 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases w915672 : l ∈ S₀
  swap
  · have h1 := w916552 l w915672 v ha
    have h2 := w097175.unit F P s r b u η v l w934459.points hmo ha h1
    have h3 : v798554 v b u r ≤ t * P.w444202 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [v836415, hπ, (Real.exp_pos _).le]
      · rw [v836415, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (w573381 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := w632393 l (Finset.mem_filter.2 ⟨w915672, c1, c2⟩)
  obtain ⟨h3, w977972⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.v032665 c2, _, ν l, _, by positivity, h3, w977972, ?_⟩
  have h4 : v918804 v (up q) = t * v558972 l := by
    rw [v918804, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have w911673 := mul_nonneg (sub_nonneg.2 (ν l).w228776) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have w376869 : max (t * P.w444202 l) (v798554 v b u 1 - (ν l).α * (t * v558972 l)) ≤ t * P.w444202 l + (1 - (ν l).α) * (t * v558972 l) :=
    max_le (by linarith) (by linarith)
  have w004267 := mul_le_mul_of_nonneg_left w376869 hχ
  rw [v190655.w159855] at h5
  rw [h4]
  linarith

end w439130.w618655
