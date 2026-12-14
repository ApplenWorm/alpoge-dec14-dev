import P.M53953
import P.M36917
import P.M35996
import P.M88644

noncomputable section

namespace w439130.v917244

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655
open Fintype (card)

namespace w403962

variable {F : Type} [Field F] [NumberField F]

def v918387 (w : AbsoluteValue F ℝ) (a : F) : Fin 2 := if w a ≤ w (1 - a) then 0 else 1

open Classical in
def w570589 (a : F) (w : FinitePlace F) : ℝ := if w a ≠ 1 ∨ w (1 - a) ≠ 1 then w874488.w370835 w else 0

lemma w355053 (w : AbsoluteValue F ℝ) {a : F} (z : Fin 2 → F) (ha : a ≠ 0) (w350689 : a ≠ 1) (ht : z 0 ≠ 0)
    (hz : z 1 = -z 0) :
    Real.log (w (z (v918387 w a) / (![a, 1 - a] : Fin 2 → F) (v918387 w a))) =
      Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) + Real.log (max (w a) (w (1 - a))) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm w350689)
  have pa := w.pos ha
  have p1 := w.pos h1
  have pt := w.pos ht
  unfold v918387
  split_ifs with h
  · simp only [Matrix.cons_val_zero, map_div₀]
    rw [Real.log_div pt.ne' pa.ne', max_eq_right h]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hz, map_div₀, w.map_neg]
    rw [Real.log_div pt.ne' p1.ne', max_eq_left (not_le.1 h).le]
    ring

lemma w064905 (w : AbsoluteValue F ℝ) {a : F} {κ : ℝ} (w336326 : 0 < κ) (w169478 : κ ≤ 1)
    (h : κ ≤ max (w a) (w (1 - a))) :
    Real.log (max (w a) 1) + Real.log κ ≤ Real.log (max (w a) (w (1 - a))) := by
  rw [← Real.log_mul (lt_max_of_lt_right one_pos).ne' w336326.ne']
  apply Real.log_le_log (mul_pos (lt_max_of_lt_right one_pos) w336326)
  rcases le_total 1 (w a) with h1 | h1
  · rw [max_eq_left h1]
    exact (mul_le_of_le_one_right (w.nonneg a) w169478).trans (le_max_left _ _)
  · rw [max_eq_right h1, one_mul]
    exact h

lemma w117431 (w : AbsoluteValue F ℝ) (a : F) : 2⁻¹ ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rw [add_sub_cancel, w.map_one] at h
  have := le_max_left (w a) (w (1 - a))
  have := le_max_right (w a) (w (1 - a))
  linarith

lemma w991282 (w : FinitePlace F) (a : F) : 1 ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rwa [add_sub_cancel, map_one] at h

lemma w755336 (a : F) (ha : a ≠ 0) (w350689 : a ≠ 1) (z : Fin 2 → F) (ht : z 0 ≠ 0) (hz : z 1 = -z 0) :
    logHeight₁ a - finrank ℚ F * Real.log 2 -
        (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), w874488.w370835 w) ≤
      w449595 (fun l => z l / (![a, 1 - a] : Fin 2 → F) l) (fun l (_ : Unit) => (![a, 1 - a] : Fin 2 → F) l)
        (fun v => v918387 v.1 a) (fun w => v918387 w.1 a) := by
  classical
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm w350689)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w ∉ S, w (z 0) = 1 ∧ w a = 1 ∧ w (1 - a) = 1 := by
    have h₁ : (Function.mulSupport fun w : FinitePlace F => w (z 0)).Finite := FinitePlace.hasFiniteMulSupport ht
    have h₂ : (Function.mulSupport fun w : FinitePlace F => w a).Finite := FinitePlace.hasFiniteMulSupport ha
    have h₃ : (Function.mulSupport fun w : FinitePlace F => w (1 - a)).Finite := FinitePlace.hasFiniteMulSupport h1
    refine ⟨(h₁.union (h₂.union h₃)).toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hw
    exact hw
  have hunit : ∀ w ∉ S, ∀ l, w ((![a, 1 - a] : Fin 2 → F) l) = 1 := fun w hw l => by
    fin_cases l
    · simpa using (hS w hw).2.1
    · simpa using (hS w hw).2.2
  have w062432 : (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), w874488.w370835 w) = ∑ w ∈ S, w570589 a w := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun w _ => by rw [finsum_eq_if]; rfl
    · intro w hw
      by_contra w945463
      apply hw
      have := hS w w945463
      simp [this.2.1, this.2.2]
  simp only [w449595]
  rw [w062432, finsum_eq_sum_of_support_subset (s := S)]
  swap
  · intro w hw
    by_contra w945463
    apply hw
    beta_reduce
    have e := w355053 w.1 z ha w350689 ht hz
    simp only [← FinitePlace.coe_apply] at e
    rw [e, (hS w w945463).1, (hS w w945463).2.1, (hS w w945463).2.2]
    simp [hunit w w945463]
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (z 0)) - Real.log (v a) - Real.log (v (1 - a)) +
      Real.log (max (v a) 1) - Real.log 2) ≤
        (v.mult : ℝ) * Real.log (v (z (v918387 v.1 a) / (![a, 1 - a] : Fin 2 → F) (v918387 v.1 a))) := fun v => by
    have e := w355053 v.1 z ha w350689 ht hz
    have k := w064905 v.1 (a := a) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (w117431 v.1 a)
    simp only [← InfinitePlace.coe_apply] at e k
    rw [Real.log_inv] at k
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have P0 := v665907.w111065 (z 0) ht S fun w hw => (hS w hw).1
  have w563048 := v665907.w111065 a ha S fun w hw => (hS w hw).2.1
  have w047994 := v665907.w111065 (1 - a) h1 S fun w hw => (hS w hw).2.2
  have H := v665907.w797624 a S fun w hw => by rw [(hS w hw).2.1, max_self]
  have D : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log 2 = finrank ℚ F * Real.log 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast InfinitePlace.sum_mult_eq
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v)
    (Finset.sum_le_sum (f := fun w => Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) +
      Real.log (max (w a) 1) - w570589 a w) fun w _ => ?_))
  · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · have e := w355053 w.1 z ha w350689 ht hz
    have k := w064905 w.1 (a := a) one_pos le_rfl (w991282 w a)
    simp only [← FinitePlace.coe_apply] at e k
    rw [Real.log_one, add_zero] at k
    have hr0 : 0 ≤ w570589 a w := by
      unfold w570589 w874488.w370835
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    try dsimp only
    rw [e]
    split_ifs with hc
    · have hr : w570589 a w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        unfold w570589 w874488.w370835
        rw [if_pos]
        by_contra hr
        push_neg at hr
        obtain ⟨_, hc⟩ := hc
        apply hc
        generalize v918387 w.1 a = l
        fin_cases l
        · simpa using hr.1
        · simpa using hr.2
      linarith
    · linarith

end w403962

open w403962 in
theorem w766237 : w525753 := by
  intro G G' hGG' hT g F _ _ a hg ha w350689
  have hG := hGG'.1
  have w579870 : 0 < finrank ℚ F := Module.finrank_pos
  have hx : ∀ l, (![a, 1 - a] : Fin 2 → F) l ≠ 0 := by
    intro l
    fin_cases l
    · simpa using ha
    · simpa [sub_eq_zero] using Ne.symm w350689
  obtain ⟨u, w674706, w961853, w498977⟩ :=
    hT (2 * g + 2) (Fin 2) F ![a, 1 - a] (by simp only [Fintype.card_fin]; omega) (by omega) hx
  have hB1 : 2 * g + 2 ≤ G^[1 + 1] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.w877084 1 g
    have := hG.v707039 h1 h1
    omega
  have w048693 : G (2 * g + 2) ≤ G^[1 + 1 + 1] g := hG.v073861 hB1
  have h2g : 2 * g ≤ G^[1 + 1 + 1] g := hG.up (by omega : 2 * g ≤ G^[1 + 1] g) (by norm_num)
  have hg3 : g ≤ G^[1 + 1 + 1] g := hG.w016201 _ g
  have hB : 2 * g + G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.v707039 h2g w048693) (by norm_num)
  have w536209 : g * G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.v904578 hg3 w048693) (by norm_num)
  have w486708 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), w874488.w370835 w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have w767044 : 0 ≤ logHeight₁ a := zero_le_logHeight₁ a
  have w375690 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hg
  have w190203 : 0 ≤ logHeight₁ a / ((g : ℝ) + 1) := by positivity
  by_cases hu : u 0 = 0
  · have w774704 : ht a ≤ G (2 * g + 2) := by simpa using (w961853 0).resolve_left (not_not.2 hu)
    have w713276 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
    have e : logHeight₁ a = finrank ℚ F * ht   a := by unfold ht; field_simp
    have w721156 : 0 ≤ ht a := by unfold ht; positivity
    have : logHeight₁ a ≤ G' g := by
      rw [e]
      calc (finrank ℚ F : ℝ) * ht a ≤ g * G    (2 * g + 2) := mul_le_mul w375690 w774704 w721156 (Nat.cast_nonneg _)
        _ ≤ G' g := by exact_mod_cast w536209
    linarith
  · have hp : v992012 (2 * g + 2) (X 0 + X 1 + C (-1) : MvPolynomial (Fin 2) ℤ) := by
      have hL := w951798 (Fin 2) (Fin 2)
      have hX : ∀ i, v992012 1 (X i : MvPolynomial (Fin 2) ℤ) := (hL 0 0 0 0).2.2.1
      have h2 : v992012 (1 + 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := (hL 1 0 (X 0) (X 1)).2.2.2.2.2.1 (hX 0) (hX 1)
      have hc : v992012 (1 + 1) (C (-1) : MvPolynomial (Fin 2) ℤ) := (hL (1 + 1) 0 0 0).2.2.2.1 (-1) (by norm_num)
      have h3 := (hL (1 + 1) 0 (X 0 + X 1) (C (-1))).2.2.2.2.2.1 h2 hc
      exact (hL (1 + 1 + 1) (2 * g + 2) _ 0).1 (by omega) h3
    have hd := w674706 _ hp (by simp)
    simp [v680926, Fin.sum_univ_two, pderiv_X, Pi.single_apply] at hd
    have hz : u 1 = -u 0 := by linear_combination hd
    have w800715 := w755336 a ha w350689 u hu hz
    have w974735 := w498977 (fun v => v918387 v.1 a) (fun w => v918387 w.1 a)
    have hsum : ∑ l, logHeight₁ ((![a, 1 - a] : Fin 2 → F) l) = logHeight₁ a + logHeight₁ (1 - a) := by
      simp [Fin.sum_univ_two]
    rw [hsum] at w974735
    have w984677 : logHeight₁ (1 - a) ≤ finrank ℚ F * Real.log 2 + logHeight₁ a := by
      have := logHeight₁_sub_le (1 : F) a
      rw [logHeight₁_one, totalWeight_eq_finrank] at this
      linarith
    have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have w823810 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have w262360 : 0 ≤ (finrank ℚ F : ℝ) * Real.log 2 := by positivity
    have hL2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ g := by nlinarith
    have hc : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 * g + 2 : ℕ) : ℝ) + 1) = 2 * ((g : ℝ) + 1) + 1 := by push_cast; ring
    have w036682 : (logHeight₁ a + logHeight₁ (1 - a)) / (((2 * g + 2 : ℕ) : ℝ) + 1) ≤
        logHeight₁ a / ((g : ℝ) + 1) + finrank ℚ F * Real.log 2 := by
      rw [hcast, div_le_iff₀ (by positivity), add_mul]
      have e : logHeight₁ a / ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) + 1) =
          2 * logHeight₁ a + logHeight₁ a / ((g : ℝ) + 1) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg w262360 hc.le]
    have w816854 : (2 * (g : ℝ) + G (2 * g + 2)) ≤ G' g := by exact_mod_cast hB
    linarith

end w439130.v917244
