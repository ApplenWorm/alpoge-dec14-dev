import P.M23574
import P.M89270
import P.M59801
import P.M50383
import P.M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T.H
open Matrix Complex w810138 w810138.w645496 w810138.w645496.T IntermediateField
theorem w144470 (base : w399838.w930260.w006228) (w293067 : w399838.w930260.w883958) (g1 : w496287) (ht : w399838.w930260.w527224) : w643685.w562594 := fun g => by
  obtain ⟨c, hc, w293067⟩ := w293067 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, w066881, g1⟩ := g1 g
  obtain ⟨C, en⟩ := w889190 g hc
  obtain ⟨κ, cs⟩ := w641496 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', w748634⟩ := w399838.w930260.w241335.w748634 w465531 (w307556 w550940 base (v560712 w550940)) (w230523.v414535 w230523.w468026) g M c 𝒯 b hM
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have w093081 := w399838.w930260.w588642.w309973 (w399838.w930260.w241335.v516095 (w143326 hM) (by positivity))
  have := adjoin.finiteDimensional w174531
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : w369169 N τ V := ⟨hτ, fun k => ⟨show _ = _ from w351777 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [w351777]
      exact (w798397 _ _).symm.trans ((congrArg w163463 (hA k).symm).trans (w798397 _ _))) _ hs).eq⟩
  have w427383 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.v655071 (ι := Fin m × w613553 g × w613553 g) (C * (N + 1))
    (fun d (σ : w300491 g) => w369169 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.w145165 hp
  obtain ⟨k₁, w456038, w475049⟩ := w748634 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ w066881 dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := w293067 τ' mk.tgt
    obtain ⟨u', -, w136914⟩ := (w994896.w422453 w550940 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.v159054 mk.tgt w136914 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.v796793 (w994896.w422453 w550940) mk
    obtain ⟨V'', p''⟩ := p'.v159054 r.1 (fun n _ => (w012244 γ n).1) (fun n _ => ⟨1, (w012244 γ n).2.1⟩) fun φ h =>
      ⟨_, w391106 γ mk.tgt h, fun n _ => (w012244 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := w293067 τ hτ
  obtain ⟨N', n1, w570428⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨w391106 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [w659925, w659925, w967573 fun n _ => w135063 (w012244 γ n).2.1 (w012244 γ n).1 ((w012244 γ n).2.2 _) ((w012244 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.v135646 γ * V l - V l * T.v135646 γ * V k + w427383 k l) * γ⁻¹.1) (by
      rw [T.w982188 w465531 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (w163463 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (w798397 _ _).trans (congrArg (· * _) (w798397 _ _))⟩)
  replace n1 := (w969539 w465531 w802910 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, w079641, w166225, w285968⟩ := w465531 g
  rw [l1, l1, ← ((w285968 _ (w079641 γ).1).2 τ hτ).2.2 _ (w079641 γ⁻¹).1, ← T.w231131, T.v135646, w545080, (w166225 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, w838305, -⟩ := ht τ k₁ N' w456038 n1
  · refine ⟨Function.ne_iff.2 (w693858 b hτ), s, s0, fun i => ?_⟩
    have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
    have w838305 : (2 : ℝ) ≤ N + 2 := by linarith
    have w553964 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans w838305
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      w643685.P.v957260 (i := w456038.2.1) (W.w249835.mono (hs i).2 ((T.up w838305 (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((w643685.w720762 _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (v185148 _ _ w838305)
    have w223984 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (v185148 (2 * C + 1) 1 w838305) _)
    refine (mul_le_mul (Nat.cast_le.2 w475049) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w223984 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel w427383 hs
    have le := w838305.trans (((w890549 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end w581521.w926680.T.H
