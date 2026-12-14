import P.M05127
import P.M86350

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w612598.Q
open Matrix Complex Filter Topology w581521.w926680
open w581521.w964983 (v930430 w595371 v376252 w731612)
open w581521.w964983.P (w963817 w893910 w733844 w099627 w006277 w350410 v207317)
open Z.w856118 (v905798)
theorem w907631 {n c : ℕ} (a : w399838.v683949.C.w413900 n c) : w399838.w693945.w236842 (fun h : w741866 w445784 => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 w575353 w484959 sep w278090 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(w687699 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, w944509]))]
  refine a.2 D l δ R k _ x hx d0 d1 w575353 w484959 fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, w278090 i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end w581521.w612598.Q
namespace w581521.w612598.Q
open Matrix Complex Filter Topology Asymptotics Metric w581521.w926680
open w692049 (v166931)
open W (v426578)
open w581521.w964983 (v930430 w595371 v376252 w731612)
open w581521.w964983.P (w902096 w963817 v834731 w893910 w006277 w350410 w054161)
open Z.w856118 (v905798)
attribute [local irreducible] w687699 v974390 w964983.v376252 w063846.w825404
theorem w759978 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (cn : w731612) (w193343 : w738794) (w130284 : v783488.w832119) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ w608293) (_ : c₁ ≤ w608293) (_ : c₂ ≤ w608293)
    (nu : w399838.v683949.C.w897510 n c₀) (w562521 : w399838.v683949.C.w541095 n c₁) (ta : w399838.v683949.C.w413900 n c₂) : ∃ c ≤ w399838.A 12 w608293, w399838.v683949.C.w571973 n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, w562521⟩ := w562521
  obtain ⟨p2, ta⟩ := w907631 ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun D Γ M Z Ξ l lv w278090 j k hk => ?_⟩
  have N : w536022 c₀ D := fun x a y b => let ⟨u1, w780697, w991243, u4, _⟩ := nu D l x a y b
    ⟨u1, w780697, w991243, ((w193343 D y b).2.2.1 x a).2.2.1, u4⟩
  have w125775 := fun y : Ξ => (w278090 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, w926680.w151962 c₁ D 1 y.1 (d := v426578 D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := w562521 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, w125775 y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := w623496 j
  have w450000 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have w456038 : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans w450000
  have w475049 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) w450000)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) w456038)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have w066881 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have w971503 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have w752523 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, w936624⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) w971503) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (v426578 D) → Fin j) → Fin (v426578 D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have w043532 := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, v974390 D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).w069986.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (v426578 D) → Fin j)) (n := Ξ.card * j ^ w293545 D.L D.y₀) (by simp)).symm
  obtain ⟨f, w357546, hf⟩ := v930599 cn w193343 w130284 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => w043532 _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have w109143 := v905798 (lv.2.2.2 q)
      have t1 := N.w697829 (z := v089970 γ y') (w125775 y) (w043532 y I) ((dl y I).trans e1)
      have t2 := N.w697829 (z := v089970 γ y') (w043532 y I) (w893910 w109143 (w043532 y' I')) (l.le.trans (d1.trans e1))
      rw [w268179 cn w109143, (N _ (w125775 y') _ (w043532 y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (w278090 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (w955612.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) w752523) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [v834731, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) w456038 (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have w780697 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [w936624]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 w475049) (by positivity))
  refine ⟨f, w357546, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((w004499 cn w193343 w130284 N (w125775 _) (ch _) (w964983.P.w473002 _ fun i => (w902096 D).smul_mem (w357546 i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end w581521.w612598.Q
