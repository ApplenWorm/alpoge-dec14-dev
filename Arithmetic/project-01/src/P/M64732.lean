import P.M93984
import P.M85943

set_option autoImplicit false
open MvPolynomial w341306
namespace w675311.B

theorem w171972.w514042 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → v288669 N A) (φ) :
    w236494 (w910061 f G) φ = f (w236494 G φ) :=
  RingHom.congr_fun (f := w236494 (w910061 f G)) (g := f.comp (w236494 G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [w236494, w910061, coeff_map]) φ

theorem w295893 : w639336 → w539223 := by
  intro o N n d u u' J _ e
  have w302158 := o.w945307
  have sl := o.w378954
  have co := o.w038961
  obtain ⟨B₂, e₂, w277002, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, w971503, hs⟩ := w302158 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ w588463 w873201 hc => ?_⟩
  have w669257 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ w669257 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear w669257
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have w107538 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have w207706 := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have w070244 : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) w v =
      w737743 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => w207706 p δ (v i) w (v i) fun x => w107538 x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (v680926 δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [v680926, w910061, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have w354928 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 w873201).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (w236494 G (e.φ t))‖ / (B₂ * R ^ e₂)) w588463 (by positivity) (fun b α => ⟨by
      rw [w910061, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → w704041 N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => w107538 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, w354928]
      exact (inv_mul_le_one₀ w873201).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (w910061 (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) w588463
        (fun j α => by rw [w910061, coeff_map]; exact (hc j α).1) x hx x1
      rw [w171972.w514042] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [w070244, w070244, w082450.v563462, w354928] at h
  refine (w801605.v796793 p0 w873201 h).trans (le_of_eq ?_)
  congr 2
  ring

end w675311.B
