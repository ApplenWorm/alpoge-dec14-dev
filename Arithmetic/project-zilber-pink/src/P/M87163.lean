import Mathlib
import P.M71941
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial)
variable {d : Type} [Fintype d]

def w479701 (𝒩 : Subring ((d → ℂ) → ℂ)) (a : d → ℂ) (h : ∀ ψ ∈ 𝒩, ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) : Subfield ℂ :=
  { 𝒩.map (Pi.evalRingHom _ a) with
    inv_mem' := by
      rintro _ ⟨ψ, hψ, rfl⟩
      by_cases h0 : ψ a = 0
      · exact ⟨0, 𝒩.zero_mem, (inv_eq_zero.2 h0).symm⟩
      · exact ⟨_, h ψ hψ h0, rfl⟩ }

theorem w884284 {F : Subfield ℂ} {ι : Type} (s : Finset ι) (l : ℂ →ₗ[F] F) (c u : ι → ℂ) (hu : ∀ i, u i ∈ F) :
    (l (∑ i ∈ s, c i * u i) : ℂ) = ∑ i ∈ s, (l (c i) : ℂ) * u i := by
  rw [map_sum, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, show u i * c i = (⟨u i, hu i⟩ : F) • c i from rfl, map_smul, mul_comm]
  rfl

theorem w584844 {X ι : Type} {𝒩 : Subring (X → ℂ)} (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) :
    (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1

theorem w720446 : w344559 := by
  intro w183657 d n _ _ K a ω ha hω
  classical
  obtain ⟨𝒩, hN, -, -, h⟩ := w183657 d K a ha
  obtain ⟨b, -, -, hb1, hb2⟩ := exists_linearIndepOn_extension (K := ℂ) (v := fun i => ω i a)
    (linearIndepOn_empty _ _) (Set.empty_subset Set.univ)
  lift b to Finset d using b.toFinite with s
  rw [Set.image_eq_range (fun i => ω i a) (s : Set d)] at hb1
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hb1 ⟨i, trivial, rfl⟩)
  let F := w479701 𝒩 a fun ψ hψ => (h ψ hψ).2.1
  obtain ⟨l, hl⟩ := (Algebra.linearMap F ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F ℂ).injective)
  choose μ hμ hμ' using fun i k => (show ∃ ψ ∈ 𝒩, ψ a = l (t i k) from (l (t i k)).2)
  have hF : ∀ i p q, ω i a p q ∈ F := fun i p q => ⟨_, (hN _).2 (hω i p q), rfl⟩
  refine ⟨s, μ, Eventually.and ?_ (eventually_all.2 fun i => ?_), fun i k => (hN _).1 (hμ i k)⟩
  · have h1 : ContinuousAt (fun w (k : s) p q => ω k.1 w p q) a :=
      continuousAt_pi.2 fun k => continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hω k.1 p q).1.continuousAt
    exact h1.eventually (LinearIndependent.eventually (𝕜 := ℂ) (E := n → n → ℂ) hb2)
  · have h1 : ∀ p q, ∀ᶠ w in 𝓝 a, ω i w p q - ∑ k : s, μ i k w * ω k.1 w p q = 0 := fun p q =>
      (h _ (𝒩.sub_mem ((hN _).2 (hω i p q)) (w584844 Finset.univ fun k : s =>
        𝒩.mul_mem (hμ i k) ((hN _).2 (hω k.1 p q))))).2.2.1 (by
          have h2 := w884284 Finset.univ l (t i) (fun k => ω k.1 a p q) fun k => hF _ p q
          have h3 : ∑ k, t i k * ω k.1 a p q = ω i a p q := by
            have := congrFun (congrFun (ht i) p) q
            rwa [Matrix.sum_apply] at this
          have h4 : l (ω i a p q) = ⟨_, hF i p q⟩ := LinearMap.congr_fun hl ⟨_, hF i p q⟩
          rw [h3, h4] at h2
          simp only [← hμ'] at h2
          exact sub_eq_zero.2 h2)
    refine (eventually_all.2 fun x : n × n => h1 x.1 x.2).mono fun w hw => Matrix.ext fun p q => ?_
    rw [Matrix.sum_apply]
    exact sub_eq_zero.1 (hw (p, q))

theorem w137795 {f g : (d → ℂ) → ℂ} {a : d → ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ w in 𝓝 a, f w * g w = 0) (h0 : ¬ ∀ᶠ w in 𝓝 a, g w = 0) : ∀ᶠ w in 𝓝 a, f w = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and h)
  refine Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => ?_
  by_contra h1
  refine h0 (Filter.mem_of_superset (ball_mem_nhds a hε)
    (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (f := g) (fun y hy => (hb y hy).1.2)
      (convex_ball a ε).isPreconnected hw ?_))
  exact (((hb w hw).1.1.continuousAt.eventually_ne h1).and (isOpen_ball.eventually_mem hw)).mono fun y hy =>
    (mul_eq_zero.1 (hb y hy.2).2).resolve_left hy.1

theorem w239122 (R : MvPolynomial d ℂ) (a : d → ℂ) : AnalyticAt ℂ (fun w => eval w R) a :=
  AnalyticOnNhd.eval_mvPolynomial R a trivial
theorem w205458 (P : Polynomial (MvPolynomial d ℂ)) {φ : (d → ℂ) → ℂ} {a : d → ℂ} (h : AnalyticAt ℂ φ a) :
    AnalyticAt ℂ (fun w => w634623 P w (φ w)) a := by
  simp only [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ => (w239122 _ a).mul (h.pow k)

section
variable {ι : Type} (ξ : ι → (d → ℂ) → d → ℂ)
def w393737 (l : ι) (f : (d → ℂ) → ℂ) : (d → ℂ) → ℂ := fun w => fderiv ℂ f w (ξ l w)
theorem w552831 [DecidableEq d] (l : ι) (f : (d → ℂ) → ℂ) :
    w393737 ξ l f = fun w => ∑ i, ξ l w i * fderiv ℂ f w (Pi.single i 1) := by
  funext w
  conv_lhs => rw [w393737, pi_eq_sum_univ' (ξ l w), map_sum]
  simp only [map_smul, smul_eq_mul]
theorem w339573 (l : ι) {f f' : (d → ℂ) → ℂ} {a : d → ℂ} (h : f =ᶠ[𝓝 a] f') : w393737 ξ l f =ᶠ[𝓝 a] w393737 ξ l f' :=
  (h.fderiv (𝕜 := ℂ)).mono fun w hw => by rw [w393737, w393737, hw]
theorem w586024 {κ : Type} (l : ι) (s : Finset κ) {n u : κ → (d → ℂ) → ℂ} {w : d → ℂ}
    (hn : ∀ k ∈ s, AnalyticAt ℂ (n k) w) (hu : ∀ k ∈ s, AnalyticAt ℂ (u k) w) :
    w393737 ξ l (fun y => ∑ k ∈ s, n k y * u k y) w =
      ∑ k ∈ s, n k w * w393737 ξ l (u k) w + ∑ k ∈ s, w393737 ξ l (n k) w * u k w := by
  rw [w393737, (HasFDerivAt.fun_sum fun k hk => (hn k hk).differentiableAt.hasFDerivAt.fun_mul
    (hu k hk).differentiableAt.hasFDerivAt).fderiv, ← Finset.sum_add_distrib, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (w393737 ξ l (n k) w)]; rfl
theorem w086170 (l : ι) (c : ℂ) (w : d → ℂ) : w393737 ξ l (fun _ => c) w = 0 := by simp [w393737]
end

theorem w405427 : w362670 := by
  intro w183657 d ι _ K a ξ ha hξ hK ψ hψ ⟨D, hD, P, hP, hP'⟩ h0
  classical
  obtain ⟨𝒩, hN, -, hX, h⟩ := w183657 d K a ha
  have w464246 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have v1 : ∀ l, ∀ φ ∈ 𝒩, w393737 ξ l φ ∈ 𝒩 := fun l φ hφ => by
    rw [w552831]
    exact w584844 _ fun i => 𝒩.mul_mem ((hN _).2 (hξ l i)) ((h φ hφ).1 i)
  have v2 : ∀ l φ, AnalyticAt ℂ φ a → AnalyticAt ℂ (w393737 ξ l φ) a := fun l φ hφ => by
    rw [w552831]
    exact Finset.analyticAt_fun_sum _ fun i _ => (hξ l i).1.mul
      (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : d → ℂ)).analyticAt _).comp hφ.fderiv)
  obtain ⟨u, hu0, hu1⟩ : ∃ u : List ι → ((d → ℂ) → ℂ) → (d → ℂ) → ℂ, (∀ f, u [] f = f) ∧
    ∀ l I f, u (l :: I) f = w393737 ξ l (u I f) := ⟨fun I f => I.foldr (w393737 ξ) f, fun _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (d →₀ ℕ) → (d → ℂ) → ℂ, ∀ α w, m α w = ∏ i, w i ^ α i := ⟨_, fun _ _ => rfl⟩
  have w204465 : ∀ I α, u I (m α) ∈ 𝒩 := fun I α => by
    induction I with
    | nil =>
      have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (hX i) (α i)
      rw [Finset.prod_fn] at h1
      rw [hu0, funext (hm α)]
      exact h1
    | cons l I ih => rw [hu1]; exact v1 l _ ih
  have ind : ∀ (s : Finset (d →₀ ℕ)) (n : (d →₀ ℕ) → (d → ℂ) → ℂ), (∀ α, n α ∈ 𝒩) →
      (∀ I, ∑ α ∈ s, n α a * u I (m α) a = 0) → ∀ α ∈ s, n α a = 0 := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro n hn hr β hβ
      by_contra hb
      obtain ⟨k, hk, w456038, w475049⟩ : ∃ k : (d →₀ ℕ) → (d → ℂ) → ℂ, (∀ α, k α ∈ 𝒩) ∧ (k β = fun _ => 1) ∧
          ∀ α, k α a = n α a * (n β a)⁻¹ :=
        ⟨Function.update (fun α w => n α w * (n β w)⁻¹) β fun _ => 1, fun α => by
          rcases eq_or_ne α β with rfl | e
          · rw [Function.update_self]; exact 𝒩.one_mem
          · rw [Function.update_of_ne e]; exact 𝒩.mul_mem (hn α) ((h _ (hn β)).2.1 hb), Function.update_self .., fun α => by
          rcases eq_or_ne α β with rfl | e
          · rw [Function.update_self, mul_inv_cancel₀ hb]
          · rw [Function.update_of_ne e]⟩
      have r1 : ∀ I, ∑ α ∈ s, k α a * u I (m α) a = 0 := fun I => by
        simp only [w475049, mul_right_comm _ (n β a)⁻¹]
        rw [← Finset.sum_mul, hr, zero_mul]
      have r2 : ∀ α ∈ s, k α a ∈ K := fun α hα => hK _ ((hN _).1 (hk α)) fun l => by
        rcases eq_or_ne α β with rfl | e
        · rw [w456038]; exact w086170 ξ l 1 a
        refine ih _ (Finset.erase_ssubset hβ) (fun α => w393737 ξ l (k α)) (fun α => v1 l _ (hk α)) (fun I => ?_) α
          (Finset.mem_erase.2 ⟨e, hα⟩)
        have h1 := (w339573 ξ l (f' := fun _ => 0)
          ((h _ (w584844 s fun α => 𝒩.mul_mem (hk α) (w204465 I α))).2.2.1 (r1 I))).self_of_nhds
        have h2 := r1 (l :: I)
        simp only [hu1] at h2
        simp only [Pi.mul_apply] at h1
        rw [w586024 ξ l s (fun α _ => w464246 _ (hk α)) (fun α _ => w464246 _ (w204465 I α)), h2, zero_add, w086170,
          ← Finset.add_sum_erase _ _ hβ, w456038, w086170, zero_mul, zero_add] at h1
        exact h1
      have h1 := algebraicIndependent_iff.1 ha (∑ α ∈ s.attach, monomial α.1 (⟨_, r2 α.1 α.2⟩ : K)) (by
        rw [← r1 [], map_sum, ← Finset.sum_attach s]
        exact Finset.sum_congr rfl fun α _ => by
          rw [MvPolynomial.aeval_monomial, hu0, hm, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl)
      have h2 := congrArg (fun R : MvPolynomial d K => R.coeff β) h1
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at h2
      rw [Finset.sum_eq_single ⟨β, hβ⟩ (fun α _ e => if_neg fun e' => e (Subtype.ext e'))
        (fun e => absurd (Finset.mem_attach _ _) e), if_pos rfl] at h2
      have h3 : k β a = 0 := congrArg Subtype.val h2
      rw [w456038] at h3
      exact one_ne_zero h3
  have hδ : AnalyticAt ℂ (fun w => ψ w - ψ a) a := hψ.sub analyticAt_const
  have w455305 : ∀ (R : MvPolynomial d ℂ) f, AnalyticAt ℂ f a →
      (∀ᶠ w in 𝓝 a, eval w R = f w * (ψ w - ψ a)) → R = 0 := by
    intro R f hf hR
    have h1 : ∀ I, ∃ f, AnalyticAt ℂ f a ∧
        (fun w => ∑ α ∈ R.support, R.coeff α * u I (m α) w) =ᶠ[𝓝 a] fun w => f w * (ψ w - ψ a) := fun I => by
      induction I with
      | nil => exact ⟨f, hf, hR.mono fun w hw => by simp only [hu0, hm, ← hw, MvPolynomial.eval_eq']⟩
      | cons l I ih =>
        obtain ⟨f, hf, e⟩ := ih
        refine ⟨w393737 ξ l f, v2 l f hf, ?_⟩
        filter_upwards [w339573 ξ l e, (R.support.eventually_all).2 fun α _ => (w464246 _ (w204465 I α)).eventually_analyticAt,
          hf.eventually_analyticAt, hδ.eventually_analyticAt, h0 l] with w e1 e2 w694113 w033666 w574061
        have w727708 := w586024 ξ l (Finset.univ : Finset Unit) (n := fun _ => f) (u := fun _ w => ψ w - ψ a)
          (fun _ _ => w694113) fun _ _ => w033666
        have w586233 : w393737 ξ l (fun w => ψ w - ψ a) w = 0 := by rw [w393737, fderiv_sub_const, w574061]
        simp only [Finset.univ_unique, Finset.sum_singleton, w586233, mul_zero, zero_add] at w727708
        rw [w586024 ξ l _ (fun _ _ => analyticAt_const) e2, w727708] at e1
        simpa only [w086170, zero_mul, Finset.sum_const_zero, add_zero, hu1] using e1
    let F := w479701 𝒩 a fun ψ hψ => (h ψ hψ).2.1
    refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun β hβ =>
      MvPolynomial.mem_support_iff.1 hβ ((Module.forall_dual_apply_eq_zero_iff F _).1 fun l => Subtype.ext ?_))
    choose n hn hn' using fun α => (show ∃ φ ∈ 𝒩, φ a = l (R.coeff α) from (l (R.coeff α)).2)
    refine (hn' β).symm.trans (ind R.support n hn (fun I => ?_) β hβ)
    obtain ⟨f, -, e⟩ := h1 I
    have e1 : ∑ α ∈ R.support, R.coeff α * u I (m α) a = f a * (ψ a - ψ a) := e.self_of_nhds
    simp only [hn']
    rw [← w884284 _ l _ (fun α => u I (m α) a) fun α => ⟨_, w204465 I α, rfl⟩, e1, sub_self, mul_zero, map_zero]
    rfl
  by_contra w713276
  have co : ∀ (k : ℕ) (Q : Polynomial (MvPolynomial d ℂ)), (∀ᶠ w in 𝓝 a, w634623 Q w (ψ w - ψ a) = 0) → Q.coeff k = 0 := by
    have e : ∀ (Q : Polynomial (MvPolynomial d ℂ)) w y, w634623 Q w y = w634623 Q.divX w y * y + eval w (Q.coeff 0) :=
      fun Q w y => by
        conv_lhs => rw [← Q.divX_mul_X_add]
        simp [w634623]
    have z : ∀ Q : Polynomial (MvPolynomial d ℂ), (∀ᶠ w in 𝓝 a, w634623 Q w (ψ w - ψ a) = 0) → Q.coeff 0 = 0 :=
      fun Q hQ => w455305 _ _ (w205458 Q.divX hδ).neg (hQ.mono fun w hw => by
        rw [e] at hw
        rw [Pi.neg_apply, neg_mul]
        exact eq_neg_of_add_eq_zero_right hw)
    intro k
    induction k with
    | zero => exact z
    | succ k ih =>
      intro Q hQ
      rw [← Polynomial.coeff_divX]
      refine ih _ (w137795 (w205458 Q.divX hδ) hδ (hQ.mono fun w hw => ?_)
        fun h1 => w713276 (h1.mono fun w hw => sub_eq_zero.1 hw))
      rwa [e, z Q hQ, map_zero, add_zero] at hw
  refine hP ((Polynomial.comp_X_add_C_eq_zero_iff (t := MvPolynomial.C (ψ a))).1 (Polynomial.ext fun k =>
    co k _ (Filter.mem_of_superset hD fun w hw => ?_)))
  have h1 := hP' w hw
  simpa [w634623, Polynomial.map_comp, Polynomial.eval_comp] using h1

end w228282.w468798.w799655
