import Mathlib

set_option autoImplicit false
namespace w837530.w946992

theorem w232604 {h h' R β U P : ℝ} (w564077 : 0 ≤ β) (w647341 : 0 ≤ U) (w047994 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (w694113 : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u w047994
  have w222759 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U w647341]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (w222759 (by linarith))
  have a3 := w694113.trans (w222759 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [w222759 a2, w222759 s0, w222759 (w222759 s0)]))
  linarith [w222759 s0, w222759 (w222759 s0), w222759 (w222759 (w222759 s0))]

theorem v952775 {h h' hM L s σ δ U W Y lL w930378 w032096 H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (w763331 : 0 ≤ L) (w383021 : 1 ≤ U) (w492572 : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (w150579 : s ≤ δ) (w930011 : 1 ≤ δ) (w613675 : δ ≤ U * X) (w679305 : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : w930378 ≤ 2) (cH : w032096 ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (w087246 : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (w105579 : 2 * c + 2 + 1 ≤ Q) (w358612 : U + 1 ≤ Q)
    (e1 : L ≤ w930378 * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (w033666 : hM ≤ U * (h' + 1))
    (w694113 : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (w032096 + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have w647341 : 0 ≤ U := by linarith
  have w778853 : 1 ≤ X := by linarith
  have w732818 : U ≤ U ^ 3 := le_self_pow₀ w383021 three_ne_zero
  have w279962 : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left w679305 w647341, le_mul_of_one_le_left H0 w383021]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) w778853
  generalize U * X = D at w613675 d1 d2
  have D1 : 1 ≤ D := w930011.trans w613675
  have w586492 : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) w105579))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) w613675 _).trans (pow_le_pow_right₀ D1 (by omega))) w492572
  have w731638 : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have w969539 : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) w613675 2
  generalize D ^ (2 * c + 2) = G at w586492 g1 g2
  generalize (Q * X : ℝ) ^ Q = T at w586492
  have w979360 : 1 ≤ G := by linarith
  have w223984 : Y ≤ W * G := (le_mul_of_one_le_left w279962 w930011).trans g2
  have w579066 : 0 ≤ W * G := w279962.trans w223984
  have w563522 : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (w150579.trans w613675) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have w617143 := mul_le_mul_of_nonneg_left (add_le_add (w563522 lL (by linarith)) ((mul_le_mul_of_nonneg_right w150579 w279962).trans g2)) (w647341.trans w732818)
  have w020316 := w563522 ((3 * (H + U) + 1) / 4) (by linarith)
  have w209388 := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have w574720 := mul_le_mul w732818 w223984 w279962 (w647341.trans w732818)
  have w251368 := le_mul_of_one_le_left w279962 w383021
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have w456038 : w930378 * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [w512847]; linarith
  have w475049 : Y + δ ^ 2 ≤ Z := by rw [w512847]; linarith
  have w303567 : U * Y + δ + w032096 + U ≤ Z := by rw [w512847]; linarith
  have w824431 : 2 * U * β * Z ≤ T := by
    rw [w512847, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right w087246 (by linarith)).trans w586492
  have w970999 : 1 ≤ Z := by linarith [one_le_pow₀ w930011 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have w047994 : 1 ≤ P := by linarith
  have w335341 : U ≤ P := by linarith
  have w704652 : 1 ≤ β := by linarith [one_le_pow₀ w047994 (n := 4)]
  have w744651 : 0 ≤ h + h' + L := by linarith
  have w277002 : 0 ≤ (h + h' + L) / β := by positivity
  have w747348 : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ w744651) (w647341.trans w732818)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) w277002))
  have w583709 : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 w694113 w277002 w747348 w583709
  have w462446 := mul_le_mul_of_nonneg_right w335341 w277002
  have w810668 := mul_le_mul_of_nonneg_right w335341 h1
  have w623347 := mul_nonneg w647341 w277002
  have w355749 := mul_nonneg w647341 h1
  have r := w232604 (U := Z) w277002 (by linarith) w047994 (hβ ▸ w583709) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) w647341).trans (mul_le_mul_of_nonneg_right w335341 (by linarith))))
    (w694113.trans ((mul_le_mul_of_nonneg_left (by linarith) w647341).trans (mul_le_mul_of_nonneg_right w335341 (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le w704652 w970999
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) w383021
  have w080042 := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) w647341
  exact ⟨by linarith, by linarith⟩
end w837530.w946992
