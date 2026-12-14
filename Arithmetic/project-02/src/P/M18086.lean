import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w357993 (A : v166225) (S T : A.M.Sub Unit) :
    0 ≤ w919496.rel S T ∧ w919496.rel S T ≤ 1 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  refine ⟨sub_nonneg.2 (w919496.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (w560912.w919790 _)).trans ((w560912.w021539 _).trans_eq hm)

private theorem w209821 (A : v166225) (T : A.M.Sub Unit) : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have h₁ := w560912.w257955 hm (w560912.v777704 T)
  have h₂ : w225675 (w560912.v777704 T) ^ 2 ≤ 1 :=
    (w560912.w626534 T).trans_le ((w560912.w021539 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (w603083 _)).1 h₂)

private theorem w365093 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) :
    4 + 2 * (K.w485201 3 * K.J) + 2 * (K.w485201 10 * K.J) + K.w485201 10 * K.J +
      K.J * (2 * K.w485201 60 + 1 + 2 * K.w485201 10) + 2 * K.w485201 4 * K.J ≤ K.w485201 2 * K.J := by
  have w513829 := hK.w388164
  have w264636 := hK.w829988 (i := 60) (by norm_num)
  have a₁ := hK.w059576 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.w059576 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.w059576 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.w059576 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.w485201 3 + 2 * K.w485201 4 + 5 * K.w485201 10 + 7 * K.w485201 60 ≤ K.w485201 2 := by
    linarith [hK.w317451 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans w513829)
  have w728137 := mul_nonneg (sub_nonneg.2 w264636) (zero_le_one.trans w513829)
  nlinarith

private theorem w253673 {A : v166225} {n : ℕ} {ι : Type} {K : v479324 A n} {q : Nat.Primes} {w892880 : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : w878527 K q w892880 1 z) : w878527 K q w892880 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem w477852 : w594301 := by
  intro w850199 w806775 w889512 w257786 w676694 w400779 w190135 w907312 w060396 corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz w040236 hω w732723 hx hx' w240261 w085086 w469651
  obtain ⟨p, w680294, w647543, w923377⟩ := w040236
  have w632629 : 0 ≤ K.J := hK.w705503.le
  set ω' : w036615 dep → ℝ≥0 := fun β => ω (G.w036615.v153197 β)
  obtain ⟨y', w598814, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have w351605 : w756867 x ≤ K.Q := le_trans (Nat.le_add_right _ _) w240261
  have w656462 : w756867 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) w240261
  have w328628 := (w907312 a hK hS V x hx w351605).1
  have w880090 := (w907312 a hK hS V x' hx' w656462).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have w045330 := w806775 K hK a.F (K.w581994 (w536022 dep))
  have w846439 := w045330.mono _ _ _ (K.w485201 50) _ 10 _ (K.Q ^ 10) hrep (hK.w841343 (by norm_num))
    (by norm_num) (hK.w078410 10)
  have w815496 := w647543 _ w846439
  have w842380 : ∀ T, A.w389865 a.q a.Λ T + K.J * w530770 (w560912.v777704 T).w219048 (V.x 0 ω').w219048 - K.w485201 10 * K.J ≤
      A.w389865 a.q p T := by
    intro T
    have hΛ := K.S.w727006.twist.ind a.q a.Λ T 1 a.w907786
    have hp := K.S.w727006.twist.ind a.q p T 1 w680294
    simp only [v166225.w781854, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := w815496.2 (w560912.v777704 T)
    have hn := mul_le_mul_of_nonneg_left (w209821 A T)
      (mul_nonneg (hK.w317451 10).le w632629)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.w389865 a.q p T ≤ K.J * w530770 (w560912.v777704 T).w219048 (V.x 0 ω').w219048 + K.w485201 3 * K.J := by
    rintro T (rfl | rfl)
    · exact w060396 a hK hS V ω p (x ⊔ x') hω w680294 w647543 ⟨hx, hx'⟩ w240261
    · exact w060396 a hK hS V ω p (x ⊓ x') hω w680294 w647543 ⟨hx, hx'⟩ w240261
  have w135836 := w923377 z hz w732723
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.w485201 60 + 1 := by
    obtain ⟨w547309, -, -, w275348, -⟩ := (w889512 K).2 dep z 0
    rw [zero_add, w547309] at w275348
    have hoff : w932892 (w060389 (a.mv z) a.F) (v987712 (w093002 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.w616100 z (w253673 hz)
    have h₁ := w045330.carry a.F (w093002 K dep z) (w346892 K dep z) (a.mv z) _ _ _ 99 1 1 a.w024166.1 hoff
      w275348 hrep
    have h₃ : K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.w485201 60) 99 1 := by
      have := w257786 K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, w547309] at this
    have w887369 := ((w676694 K hK).2 a.F a.w975828 a.w024166
      (w850199 K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have w715732 := hK.w695891 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at w715732
      omega
    have hd := w400779 K hK a.F _ _ _ _ _ _ _ 99 100 1 1 w887369 h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have w378092 := (V.w247121 0 ω' γ).2
  have w889936 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.w499190 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.w499190 0 ω' γ : ℤ) : ℝ) := by
      simp only [v235887.w516549.val, a.w396783]
      exact A.v089970.one Unit _
    rw [← e]
    exact w469651
  have hIB := w190135 K.S.c₀ K.J ((V.w499190 0 ω' γ : ℤ) : ℝ) (K.w485201 3 * K.J) (K.w485201 10 * K.J)
    (K.w485201 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.w727006.twist w328628 w880090 w680294 w632629 w889936 (hsub _ w085086) heU w842380 w135836
  obtain ⟨hr0, hr1⟩ := w357993 A (x.eval V.val) (x'.eval V.val)
  have w358223 : a.v494687 0 (x'.eval V.val) = A.w389865 a.q a.Λ (x'.eval V.val) := by
    simp [v235887.v494687, a.w396783]
  have w658518 : a.v494687 z (x.eval V.val) = A.w389865 a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.w499190 0 ω' γ : ℤ) : ℝ) * w919496.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * w919496.rel (x.eval V.val) (x'.eval V.val) + 2 * K.w485201 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w378092 w632629) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.w317451 4).le) w632629) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left w598814 (by norm_num : (0 : ℝ) ≤ 2))) w632629
  have hE := w365093 hK
  rw [w358223, w658518]
  linarith

end w439130.w906888.w682013.v992012
