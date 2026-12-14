import P.M89575
import P.M99357
import P.M91580

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace v286093
open w810138.F

theorem w705671 {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (w575353 : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 w575353)
  have w685942 := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (w685942.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min w575353 e0)
  refine ⟨_, min_le_left _ _, lt_min w575353 e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v w573381 => ?_⟩
  have e1 := ((w685942.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [w573381, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem v784864 (fill : w810138.w666576) (w595379 : w810138.w325207) (w456038 : v575289) (w475049 : v952115) (w595371 : w738794) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614)
    (w331580 : F.w410663) (ch : v568754.w832119) (ho : v568754.w444342) (w144888 : v568754.w814104) (lo : v568754.w025473) (rk : F.w284941) : w655437 := by
  intro D M κ _ θ 𝒯 m0 w894543 b U y o
  have w109143 : ∀ γ ∈ D.w499190 M, w323984 D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : w059429 (D.w499190 M) (D.v460018 U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact w688049 (w109143 γ h) hx.1
  have pa : ∀ γ ∈ D.w499190 M, ∀ x ∈ D.X, w478944 (θ x) (θ (v089970 γ x)) := fun γ h x hx =>
    (b.sep x hx _ (w688049 (w109143 γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.w499190 M, ∀ x ∈ w059429 (D.w499190 M) (D.v460018 U y), v089970 γ x ∈ w059429 (D.w499190 M) (D.v460018 U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (w963817 _ _ _).symm⟩
  have w807418 : ∀ c₀, ∀ z ∈ w059429 (D.w499190 M) (D.v460018 U y), θ z c₀ ≠ 0 → ∃ x ∈ D.v460018 U y, θ x c₀ ≠ 0 ∧ v343061 θ c₀ z = v343061 θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [v343061, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, w338389⟩ := b.full
  have w226452 : ∀ f ∈ w357546 θ, D.w750543 f ∧ ((∀ x ∈ D.v460018 U y, f x = 0) → ∀ x ∈ w059429 (D.w499190 M) (D.v460018 U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((w338389 j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, w387345 hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine w084031 fill w595379 w456038 w475049 w595371 b.model sub ⟨y, w828154 _ _ (w529582 o.1)⟩
    (fun f a f' a' h => ((w924829 D U y o).2.2.2.2.2.2.2.1 f f' (w226452 f a).1 (w226452 f' a').1 fun x hx =>
      h x (w828154 _ _ hx)).imp (w226452 f a).2 (w226452 f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 w894543 b U y c₀ o q
    refine ⟨R, a, w822678.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := w807418 c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, w484959, hK⟩ := lo D M κ θ 𝒯 m0 w894543 b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have w296434 : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK w296434
    have sc : IsCompact (K ∩ w059429 (D.w499190 M) (D.v460018 U y)) := by
      have := w484959.inter_right ((((w331580 D U y o).1 K kX w484959).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.w499190 M, Z = v089970 γ '' D.v460018 U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(v159054 lv w599009 (w109143 γ a) o).2.1]; exact w588293 (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun w573381 => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, w109143 γ a, rfl⟩, _, ⟨w, hw, rfl⟩, w573381⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have w130284 : ∀ c, Continuous fun p : ↥(K ∩ w059429 (D.w499190 M) (D.v460018 U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.w499379 c).1).1.mono fun v w573381 => kX w573381.1).restrict.comp continuous_fst
    have w246440 := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi w130284) ((w130284 c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have w337609 : θ z = θ z c₀ • v343061 θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, w573381, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, v343061 θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun w337609 i
        rw [pr, congrArg norm w337609, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX w573381)
      have := st _ (inv_mem a) _ hz
      rw [← w963817, inv_mul_cancel, v834731] at this
      refine ⟨(⟨v, w573381, this⟩, v343061 θ c₀ (v089970 δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • v343061 θ c₀ (v089970 δ v)
      rw [smul_smul, ← e]
      exact w337609.trans (congrArg (· • v343061 θ c₀ (v089970 δ v)) (congrFun e c₀))) w246440 (op.inter_closure ⟨w296434, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [v343061, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := w807418 c₀ z hz z0
    obtain ⟨o', em⟩ := (w497427 D U y o).1 x hx
    obtain ⟨r, Φ, w575353, p0, mem, w309973, inj⟩ := w144888 D M κ θ 𝒯 m0 w894543 b U x o'
    rw [w898133 hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := w705671 (g := fun w => θ (Φ w)) w575353
      (differentiableOn_pi.2 fun c => w309973 _ (b.w499379 c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨w828154 _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end v286093

end w581521
