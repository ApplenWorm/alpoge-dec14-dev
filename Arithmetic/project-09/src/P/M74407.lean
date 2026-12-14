module
public import P.M05115
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open NumberField w439130.V w439130.V.w618655 w439130.V.w564828 w439130.V.w214750 w439130.V.w214750.v518328
open Fintype (card)

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, w000881⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w000881⟩

private theorem w961805 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : v294081 K F} {e e' : ℕ}
    (h : e ≤ e') (hz : w845992 e' y z) : w845992 e y z := fun f hf => hz f (w968506 h hf)

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [v294081.val, hx]

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]; exact map_zero z.φ

private theorem w651234 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (v767216 z)

private theorem v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, v767216, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [w557432 z hx, w557432 z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem w908456 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem w587092 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ w542240 w n := by
  unfold w542240; split_ifs <;> positivity

private theorem w268106 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    w542240 w m ≤ w542240 w n := by
  unfold w542240; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem w593823 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) (w513829 : w384897 G^[4]) {E : w198150}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (w355395 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, w854558 g E.y (D a (E.y i))) (hτ : ∀ a, w854558 (G g) E.y (τ a))
    (hf : w854558 (G g) E.y f) :
    w854558 (G^[6] g) E.y (w025731 D τ b f) ∧ w854558 (G^[7] g) E.y (w025731 D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.v269580 g).le
  have w083319 : ∀ u : Fin s → E.K, (∀ a, w854558 (G g) E.y (u a)) →
      w854558 (G^[5] g) E.y (w693344 D u) ∧ w854558 (G^[5] g) E.y (w693344 D u)⁻¹ := fun u hu =>
    w513829 E (G g) s D u (w355395.trans hg) (hs.trans hg) (fun a i => w968506 hg (hD a i)) hu
  have w974735 : ∀ a, w854558 (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have w727708 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have w586233 : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : w854558 (G^[6] g) E.y (w025731 D τ b f) := by
    rw [w025731, div_eq_mul_inv, w727708]
    exact (hL.1 E (G^[5] g) _ _ (w083319 _ w974735).1 (w083319 τ hτ).2).2.1
  exact ⟨hρ, by rw [w586233]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem w314348 : w507920 := by
  intro G hG hL hC w778637 w911481 w513829 E g s γ _ c D τ b hc hs hD hτ w735763 F _ _ z w hz hzJ w113067 x w183303 hx
  have hg : g ≤ G g := (hG.v269580 g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → w854558 (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (w968506 (hG.w324033 hi le_rfl) hf)
  have hsize := fun f (hf : w854558 (G g) E.y f) =>
    w593823 hG hL w513829 b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, w550054⟩ := hsize x (w968506 hg hx)
  have w574023 : w025731 D τ b x ∈ z.A := hA (by norm_num) hρ
  have w172648 : (w025731 D τ b x)⁻¹ ∈ z.A := hA (by norm_num) w550054
  let S : Set E.K := {f | f ∈ gen c ∧ w854558 (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ w854558 (G g) E.y f.1 := fun f => f.2
  have w114754 := hC E (G g) (hc.1.trans hg)
  have w704948 : S.Finite := w114754.1.subset fun f hf => hf.2
  let _ : Fintype S := w704948.fintype
  have w279961 : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) w114754.1).trans w114754.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.w324033 hi le_rfl
  have w355395 : card E.τ ≤ G^[7] g := hc.1.trans (hG.w016201 7 g)
  have w502249 : ∀ f : S, w854558 (G^[7] g) E.y (w025731 D τ b f) := fun f =>
    w968506 (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have w734877 : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : w845992 (G (G^[7] g)) E.y z := by
    rw [← w734877]; exact w961805 (hG.w324033 (by norm_num) le_rfl) hz
  have w729679 : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← w734877]; exact hG.w324033 (by norm_num) le_rfl)
  have w107972 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, w391705 O strict (algebraMap E.K _ (w025731 D τ b f)) (algebraMap E.K _ f)) →
        w391705 O strict (algebraMap E.K _ (w025731 D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => w911481 E g s γ c D τ b hc w735763 O hO strict
      (fun f hf w596599 => h ⟨f, (⟨hf, w596599⟩ : f ∈ gen c ∧ w854558 (G g) E.y f)⟩) x w183303 hx
  have w881154 : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (w025731 D τ b x)) ≤ w542240 w (G^[12] g) := by
    by_cases h0 : z.val (w025731 D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.w877084 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact w587092 w _
    have w713276 : w025731 D τ b x ≠ 0 := w651234 z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (w025731 D τ b x) ≠ 0 := (map_ne_zero _).2 w713276
    obtain ⟨N, hN, w595136, k, hk⟩ := w778637 E (G^[7] g) S Unit (fun f => w025731 D τ b f)
      (fun _ => (w025731 D τ b x)⁻¹)
      ⟨w355395, w279961.trans (h7 (by norm_num)), w502249⟩
      ⟨w355395, by rw [Fintype.card_unit]; have := hG.w877084 7 g; omega, fun _ => w550054⟩
      (fun O hO ha => ⟨(), by
        have hr := (w107972 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (w113067 f.1 (hS f).1 (hS f).2).1)
    rw [v122144 z w574023 w172648, map_inv₀] at hk
    have hpos : 0 < w (z.val (w025731 D τ b x)) := w.pos h0
    refine ⟨N, w595136, w729679 hN, ?_⟩
    calc w (N : F) * w (z.val (w025731 D τ b x))
        ≤ w542240 w (G (G^[7] g)) * (w (z.val (w025731 D τ b x)))⁻¹ * w (z.val (w025731 D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = w542240 w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ w542240 w (G^[12] g) := w268106 w (w729679 le_rfl)
  refine ⟨w881154, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, w542240 w n = 1 := fun n => by simp [w542240, hna]
  obtain ⟨N, w595136, hNM, w226332⟩ := w881154
  rw [hs1, w908456 w hna hfac w595136 hNM, one_mul] at w226332
  refine lt_of_le_of_ne w226332 fun w653026 => ?_
  have w713276 : w025731 D τ b x ≠ 0 :=
    w651234 z fun h => by rw [h, map_zero] at w653026; exact zero_ne_one w653026
  have w288221 : x ≠ 0 := w651234 z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : w854558 (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have w171864 : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, w854558 (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => w025731 D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (w025731 D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then w025731 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.w889322 (G^[7] g) a := by
    refine ⟨w355395, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.w877084 3 g
      have := hG.v707039 (i := 3) (x := card S) (y := 3) (w279961.trans (hG.w324033 (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact w502249 f
      · exact w968506 (hG.w016201 7 g) hx
      · exact w968506 (h7 (i := 1) (by norm_num)) hxi
      · exact w550054
  have w172889 : E.w889322 (G^[7] g) small := by
    refine ⟨w355395, w279961.trans (h7 (by norm_num)), fun f => ?_⟩
    show w854558 (G^[7] g) E.y
      (if w (z.val f) = 1 then w025731 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact w502249 f
    · exact w968506 (h7 (i := 1) (by norm_num)) (hS f).2
    · exact w968506 (h7 (by norm_num)) (hfi f)
  have w447556 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra w264725
    push Not at w264725
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 w288221)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have w079759 : 1 ≤ O.valuation (algebraMap E.K _ (w025731 D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 w713276)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, w391705 O True (algebraMap E.K _ (w025731 D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then w025731 D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        w264725 f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd w079759 (not_le.2 ((w107972 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (w113067 f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [v122144 z hxA w171864, map_inv₀, hx1, inv_one]
    · show w (z.val (w025731 D τ b x)⁻¹) ≤ 1
      rw [v122144 z w574023 w172648, map_inv₀, w653026, inv_one]
  obtain ⟨N', hN', w681756, k, hk⟩ := w778637 E (G^[7] g) _ S a small hFa w172889 w447556 F z w hgen hwa
  rw [hs1, w908456 w hna hfac w681756 (w729679 hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then w025731 D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (w113067 k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [v122144 z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end w439130.v262029.w374723.w192557
