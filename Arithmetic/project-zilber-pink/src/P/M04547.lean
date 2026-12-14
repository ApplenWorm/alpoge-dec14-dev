import P.M02356
import P.M23450

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w056784 (w054713 w541745)

def w306514 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∀ r (c₀ : w247873 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (w122178 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ w679305 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end w228282.w468798
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w056784 (w054713 w541745)

theorem w483430 {w568087 : ℕ} :
    w928204 w568087 → w228282.w971503 → w701186 → w964836 → v193248 → w673566 → w423427 → w036453 → w564311 → w755621 → w930417 → w659764 → w306514 w568087 := by
  intro good _ w841755 w513187 w382937 w204465 w042383 w050705 w965897 w580079 w299775 w131620 g
  classical
  have w378092 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := w378092 M hM hd
  obtain ⟨c', w942810, hG'⟩ := w378092 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have w889174 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.w441847.2.1
  let up : w247873 g r M → w247873 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have w974735 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, w734129, hpure⟩ := w382937 g r
  let Ok : Finset (w247873 g r (M * M)) × (w612121 (g + r) → w247873 g r M) × w529675 g M × (Fin g → w529675 g M) × (Fin r → w529675 g M) →
      w541248 (g + r) → Prop := fun i v => (w524132 w942810 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ w370598 (w982834 g r) (co (M * M)) i.1 ∧ (w310518 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.v343061 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : w122178 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨w619423, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, w890298, hU, w512847⟩ := (w204465 g r _ c' w942810 hG').2 𝒰 w619423 _ hc₀
    obtain ⟨𝓜, w245098, hinv, w123776, hM'⟩ := w042383 g r _ c' w942810 hG' 𝒰 w619423 _ hc₀ U w890298 hU
    obtain ⟨hΓ, w976298, hx⟩ := w890298
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ w370598 (w982834 g r) (co (M * M)) 𝒰 := fun v => by rw [w976298]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.v343061 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [w719675, Option.elim, F.v343061, w974735]
    have w713276 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v w573381 j hj =>
      w974735 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 w573381).2 _ hj
    have w965683 : ∀ v ∈ U.Ω, w814753 M (v918804 (sym v)) θ ≠ 0 := fun v w573381 => w521492 M _ θ ▸ w713276 v w573381 _ hθ
    obtain ⟨P, hP⟩ := w512847 ⟨v1, (hO _).2 hv1.1⟩
    have w008207 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have w368208 := hinv _ hθ
    simp only [w974735] at w368208
    obtain ⟨w451795, -, n, hn, hw⟩ := w965897 g r M _ c' w942810 hG' hM w889174 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, w345261, w522544, hC⟩ := w580079 _ _ U _ 𝓜 w008207 (w310518 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := w245098 _ ((hH _).1 (hpure _ ((w513187 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : w541248 (g + r), sym (w074208 (v918804 (sym v))) = v918804 (sym v) := fun v =>
              w809892 (by rw [v918804, transpose_submatrix, w620206])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [w310518, of_apply, Fin.addCases_left, ← w521492, div_eq_mul_inv (w901389 _ _ _)]
            exact 𝓜.mul_mem h1 w368208
          · simp only [w310518, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact w874083 _
        · simp only [w310518, of_apply, Fin.addCases_right]
          exact w008207.w107538 _ (𝓜.mul_mem (w245098 _ ((hH _).1 (w734129 M _))) w368208) _)
      (𝓜.pow_mem w368208 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := w451795 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v w573381 => ⟨hl v (hU.mem v w573381) (w965683 v w573381), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v w573381)
        have w911673 := U.w795163 γ hγ v w573381
        have h7 := w965683 v w573381
        simp only [w521492]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have w112801 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, w522544 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (w713276 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := w112801 v1 ⟨⟨w619423, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, w342198, w734784, w868705, w690237⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, w694113, w033666, w574061, w727708, w586233, w734877⟩ := w299775 _ _ U v1 C δ (w008207.w464246 δ hδ) w734784
      (hCf ▸ (w008207.alg δ hδ w345261).mono C.sub) fun γ hγ v w573381 => ⟨w345261 γ hγ v (C.sub w573381), (w690237 γ hγ).1 v w573381⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => w586233 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, w734784]; exact (w123776 δ hδ).2
    have w264725 : C'.W = U'.Ω := w694113.trans e2.symm
    obtain ⟨P', hP'⟩ := w131620 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.w667821 v1 C'.mem⟩ (w264725 ▸ C'.w846424)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.w462907, fun v w573381 => hU.mem v (hsub w573381), ?_,
      fun v w573381 v' hv' h => e1 ▸ hU.sep v (hsub w573381) v' (hsub hv') (funext fun j => by rw [← w586233, ← w586233, h]), hcon⟩,
      ⟨⟨w264725, w033666.trans w342198⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (w734877 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v w573381 => ⟨w713276 v (hsub w573381) _ hc₀, fun j => (w586233 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [w727708, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.w609506
      refine ⟨|K|, fun v w573381 i j => (hK v (hsub w573381) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [w574061]
      exact (w690237 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v w573381 => h.2 v (hsub w573381)⟩
    · rw [w574061]
      exact (w123776 _ (w868705 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, w734784]
      exact w112801 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v w573381 h0 => ?_⟩
  obtain ⟨𝒰, w619423, h𝒰⟩ := w052698 ((w841755 g r _ c' w942810 hG').off _ w573381)
  obtain ⟨f, hf⟩ := (w204465 g r M c 𝒯 hG).1 c₀ v w573381 h0
  choose k hk using ((w841755 g r M c 𝒯 hG).off _ w573381).2
  have h2 : sym (w074208 (v918804 (sym v))) = v918804 (sym v) := w809892 w573381.2.1
  obtain ⟨y, hy⟩ := (w050705 g M hM w889174).1 (w074208 (v918804 (sym v))) (by show sym _ ∈ w499241 g; rw [h2]; exact w573381.2)
  rw [h2] at hy
  have w112801 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨w619423, (h𝒰 _).2 (by rwa [w974735]), (h𝒰 _).2 (by rw [w974735]; exact hk none)⟩,
      ⟨w573381, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (w965897 g r M _ c' w942810 hG' hM w889174 (by rw [sq]) _ y _).2.1 v w573381 (w521492 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, w112801⟩, rfl⟩, hX _ v w112801⟩

end w228282.w468798
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w056784 (w054713 w541745)

theorem w559551 {w568087 : ℕ} :
    w966260 → w502376 → w447469 → w518247 → w065105 → w927262 → w810138.w468798.w971503 → w827510 → w525363 → w149117 → w694770 → w306514 w568087 → w793860 → w039645 w568087 := by
  intro n1 w888237 w345313 w953975 w393428 w892391 w747348 w615340 w744023 w345364 germ atlas fin g
  classical
  have w378092 := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨w499379, hs⟩ ⟨t1, w038255, w713276⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := w378092 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (w074208 (T t)) = T t := fun t ht => w809892 (hs t ht).1
  set α : ℂ → w541248 (g + r) := fun t => w074208 (T t) with hα
  have w257099 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ w982834 g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (w499379 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (w257099 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : w591428 Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : v359527 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.w050328, Y.full.w074208⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := w888237 _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h w038255
    exact w713276 (by rw [← hsym _ w038255, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := w345313 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := w953975 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, w557112, w313712, w289976, w363338⟩ := w892391 _ _ s t Y.U _ C α ρ a X
  have w911673 := w393428 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨w780697, hu2, hsum, w148330, hmem⟩ := w747348 _ _ X.c a X.Δ X.D X.w754461 hcan w557112 w313712 w289976
  have hw0 : a w780697 ∈ X.D := X.w754461.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a w780697), w ∈ X.D := X.w754461.w575932.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 w780697, u ∈ X.Δ := X.w754461.isOpen.mem_nhds hu2
  have hG : C.G = C.w517287 := funext fun v => by simp [w591428.G, hF.all.2]
  have hc : (fun w => 1 * X.w656176 w * (C.w517287 (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : w906474 ℂ X.w656176 {a w780697} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.w779332 i j _ hw0
  have w573381 : ∀ i : t, ev (sym (α w780697)) (v407895 X.c (.inr i) (a w780697)) = 0 := fun i => by
    have hz := (w911673 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [w363338 _ hw0 _ hz.2, ← (X.val w780697 hu2).1]
    exact w615340 _ _ X.w656176 X.σ _ _ hg0 (X.w484214 _ hw0) (hD.mono fun w hw => (w911673 w hw).2.1) (X.w086263 _ hw0).2.1 hz.1
  obtain ⟨E, hE, w000881⟩ := w744023 _ s t (sym (α w780697)) (fun i => v407895 X.c i (a w780697))
    (fun i => deriv (fun t => a t i) w780697) w573381 hsum (X.w754151 w780697 hu2)
  have hdn : w007618 X.c (a w780697) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ w441061
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have w630299 := (X.w754461.w464246 w780697 hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 w780697, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, w630299.eventually w441061, w630299.eventually hψ.eventually_analyticAt] with u hu hk w421116
      have hau := (X.w754461.w464246 u hu).differentiableAt
      refine ⟨w421116.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u w421116.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← w716633 (fun i j => (hcan i j _ (X.w754461.maps hu)).differentiableAt) hau,
        w741565 (Filter.mem_of_superset (X.w754461.isOpen.mem_nhds hu) w313712), w710913]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 w780697, ψ (a u) - ψ (a w780697) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a w780697) ε) (fun w => ψ w - ψ (a w780697)) a w780697 isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a w780697)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [w634623, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.w754461.ind w780697 hu2) ((w630299.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have w890221 := fin g r _ _ Y.U _ C X.Q X.D (a w780697) X.s X.w656176 1 Y.mu hF
    ⟨⟨X.w754461.w575932, X.w754461.conv, hw0⟩, ⟨X.w548328, X.w779332⟩, fun w hw => ⟨⟨(X.w228561 w hw).1, C.sub (X.w086263 w hw).1, fun j => by
      have := (X.w228561 w hw).2 j
      rw [← (w911673 w hw).1] at this
      exact this⟩, (X.w086263 w hw).2.1⟩, by rw [Matrix.one_mul, X.w479701 w780697 hu2, ← hG]; exact (X.val w780697 hu2).2.2⟩
  simp only [hc] at w890221
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, w114966, w424745⟩ := w890221 hdn w148330 hmem
  rw [X.w479701 w780697 hu2] at w424745
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : w052118 (g + r) (s ⊕ t) (w768082 (g + r) × w768082 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, w114966 _ (X.w754461.maps hu), congrArg sym (X.w479701 u hu)⟩
  obtain ⟨w504272, hsub, -⟩ := hn.w831843 _ (hB w780697 hu2)
  have g1 := (germ g r 𝔩 (sym (α w780697))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.w408794
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) w780697 (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α w780697))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han w257099 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨w456038, w475049, w303567⟩ := (w345364 g r 𝔩 _ w504272).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at w456038 w475049 w303567
  refine ⟨𝔩, w456038, fun u hu => by rw [w475049, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have w105903 : w531691 0 fun u (i : s) => Sum.elim (α u) (fun p => F.v343061 (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.v343061 (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := w686264 s _ w105903 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := w686264 s _ w105903 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := w424745 E w000881
  rw [Fintype.card_coe] at hE
  omega

end w228282.w468798
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w056784 (w054713 w541745)

theorem w319718 {w568087 : ℕ} :
    w928204 w568087 → w008834 → w701186 → w473844 → w490032 → w640159 → w673566 → w028416 → w827647 → w099932 → w178629 → w646438 w568087 := by
  intro good w659776 w841755 cl w345179 w182488 w204465 root w555182 w969884 least g
  have w378092 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := w378092 M hM hd
  have hB := w841755 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ w982834 g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, w857782⟩ := hW.2.1
  obtain ⟨𝒰, w619423, h𝒰⟩ := w052698 (hB.off T1 (hWs _ w857782))
  obtain ⟨c₀, hc₀⟩ := w619423.2 none
  obtain ⟨U, ⟨hΓ, w976298, hx⟩, hU, -⟩ := (w204465 g r M c 𝒯 hG).2 𝒰 w619423 _ hc₀
  obtain ⟨hhom, hprime⟩ := w182488 _ _ (w982834 g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, w233979⟩ := (w659776 g r).2.1
  obtain ⟨P, hP, w512847, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (w233979 T1 (hWs _ w857782)).1).2.2.2 x (w006170 w619423 hx0)
    rw [(w233979 T1 (hWs _ w857782)).2.1] at this
    exact this hrel) W hW ⟨T1, w857782, hWs _ w857782, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have w865262 : ∀ T ∈ w370598 (w982834 g r) (co M) 𝒰, w074208 T ∈ U.Ω ∧ U.x (w074208 T) = w719675 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [w976298, hx, Set.mem_preimage]
    simp only [w809892 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, w346592⟩ := w555182 _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := w512847 hz
    exact ⟨_, (w865262 T hT).1, (w865262 T hT).2⟩
  have w310109 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ w370598 (w982834 g r) (co M) 𝒰 := fun p hp => by
    have := w310109 p hp
    rwa [w976298] at this
  have hxp : ∀ v, U.x v = w719675 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := w969884 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.w462907 γ (hle hγ)).1,
    fun p hp => hU.mem _ (w310109 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, w120671⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at w120671
  have w739831 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.w831843 T hT).1, (hn.w831843 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact w739831 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, w739831 p hp, (w120671 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (w120671 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := w346592 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (w310109 p hp) _ (w865262 T h3).1 (hpx.trans (w865262 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((w345179 _ _).2 γ (U.w795163 γ hγ _ (w310109 p hp))).2.1, ← hh, w809892 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.w050415 _ (h1 j)).2.1⟩, h2⟩

end w228282.w468798
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w056784 (w054713 w541745)

theorem w682557 {w568087 : ℕ} (r : w775258) (e : Ext) (go : w928204 w568087) : w039645 w568087 ∧ w646438 w568087 :=
  have w491428 : w005369 := r.w491428
  have w214391 : w640159 := r.w214391
  have w754126 : v193248 := r.w754126 e.w846345 e.w224723
  have w075461 : w648325 := r.w075461
  have w728376 : w673566 := r.w728376 e.hL2 e.w051665 e.w176739 e.w751528 e.w556812 e.w849527 e.w860498 e.w686387 w075461 w214391 w754126
  have w211875 : w028416 := r.w211875
  have w364472 : w850570 := r.w364472 e.w849527 e.w435004
  have w037865 : w275580 := r.w037865 e.w926483
  have w535257 : w424354 := r.w535257 e.w849527 e.w926483 w364472 w037865
  have w756160 : w158082 := r.w756160 e.w268695 e.w803316 e.w929742 e.w741362 e.w203289 e.w392273 e.w896231 w211875 w535257
  have w596268 : w613173 := r.w596268
  have w729574 : w659764 := r.w729574 e.w183395 e.w929742 e.w392273
  have w942531 : w588623 := w524012 e.w860498 e.w595136 w491428 w214391 w754126 w728376 w756160 w596268 w729574
  have w502309 : w232756 := r.w502309 e.w721042 e.w315701
  have w472402 : w694770 := r.w472402 e.w846345 e.w813406 e.w751528 w502309
  have w057518 : w231195 := r.w057518 e.w638498 e.hJ2 e.w849527
  have w238560 : w530718 := r.w238560 e.hJ1 e.hJ2 e.w846345 e.w221579
  have w376063 : w697855 := r.w376063 e.w176739 w238560
  have w019170 : w423427 := r.w019170 e.w224723 w075461 w754126 w057518 w376063 w756160
  have w733776 : w036453 := r.w733776 e.w450594 e.w403607 e.w026017 e.w617111
  have w550440 : w564311 := r.w550440 e.hL2 e.w051665 e.w176739 e.w849527 e.w950406 e.w224723 e.w860498 w754126 w733776
  have w108008 : w755621 := w169480 e.w849527 e.w950406 e.w595136
  have w910931 : w930417 := r.w910931 e.w595136 w596268
  have w684644 := w483430 go e.w224723 e.w860498 e.w030388 w754126 w728376 w019170 w733776 w550440 w108008 w910931 w729574
  have w145212 : w178300 := r.w145212
  have w760078 : w983438 := r.w760078 e.w721042 e.hJ1 e.w846345 e.w984489
  have hHT : w527224 := r.hHT e.w846345
  have w845159 : w278169 := r.w845159 w760078 hHT e.w156710
  have w914341 : w056011 := r.w914341 e.w048807 w760078 hHT e.w289002 w845159
  have w862855 : w787754 := r.w862855 e.hJ1 e.w846345 e.w539817 e.w427030 e.w417376
  have w874383 : w806324 := r.w874383
  have w077783 : w582121 := r.w077783 e.hL2 e.w051665 e.w176739 e.w849527 w238560 w502309 w874383
  have w140456 : w007165 := r.w140456 w760078 hHT
  have w733793 : w943318 := r.w733793 e.w813406
  have w962639 : w744042 := r.w962639 e.w721042 e.w315701 e.w846345 e.w111620 e.w156710 w733793
  have w728182 : w593234 := r.w728182 hHT w140456 w962639
  have w582426 : w275361 := r.w582426
  have w474463 : w301589 := r.w474463
  have w265331 : w394188 := r.w265331 e.hJ1 w238560
  have w038428 : w872626 := r.w038428 e.w887311 e.w813406 e.hK2 w364472
  have w181020 : w558988 := r.w181020 e.w721042
  have w051642 : w646686 := r.w051642 w760078 hHT w962639
  have w723978 : w783883 := r.w723978 e.w721042 e.hJ1 e.w846345 e.w984489 w038428 w181020 w733793 w051642
  have w731079 : w872523 := r.w731079
  have hD0 : w109557 := r.hD0 w731079 w728182 w474463 w265331 w723978
  have w148919 : w462992 := r.w148919 w733793 w914341
  have w537358 : w352017 := r.w537358 w728182 w582426 w474463 w265331 w723978 hD0 w148919
  have w382648 : w809543 := r.w382648 e.w221579
  have w067506 : w481495 := r.w067506 e.hJ1 w914341 w051642
  have w796542 : w905866 := r.w796542 e.w721042 e.hJ1 e.w846345 w238560 w038428 w382648 w733793 w914341 w067506
  have w390048 : w926680 := r.w390048 w728182 w914341 w582426 w265331 w796542
  have w283024 : w300114 := r.w283024 w731079
  have w807293 : w969794 := r.w807293 w731079 w283024
  have w122999 : w350496 := r.w122999 e.w057649 e.w051665 w731079 w807293
  have w439390 : w099932 := w317432 e.hL2 e.w828501 e.w057649 e.w051665 e.w176739 e.w751528 e.w207139 e.w717386 e.w849527 e.w853299 e.w417376 w914341 w862855 w077783 w537358 w390048 w122999
  have w277902 : w719271 := r.w277902 e.hL2 e.w847376 e.w828501 e.w000250 e.w051665 e.w176739
  have w836096 : w576888 := r.w836096 e.w721042 e.w595136 e.w813406 w535257
  have w200459 : w559638 := r.w200459 e.w643367 e.w327293 e.w051665
  have w353562 : w313873 := r.w353562 e.w721042 e.w315701 e.w057649
  have w353705 : w792789 := r.w353705 e.w831488 e.w327293
  have w679641 : w004331 := r.w679641 e.w643367 e.w327293
  have w386862 : w901557 := r.w386862 e.w057649 e.w751528 e.w717386 w353705 w679641
  have w294276 : w424917 := r.w294276 e.w057649 e.w051665 e.w751528 e.w207139 w386862
  have w984752 : w793860 := w036958 e.w721042 e.w741362 e.w243319 e.w347809 e.w373022 w145212 w211875 w439390 w277902 w836096 w200459 w353562 w294276
  have w321474 := w559551 e.hN1 e.w443466 e.w237989 e.w489197 e.w394127 e.w743545 e.w900013 e.w263003 e.w645917 e.w077218 w472402 w684644 w984752
  have w752217 : w827647 := w566689 e.w268695 e.w803316 e.w741362 e.w243319 e.w813406 e.w203289 e.w896231 e.w588374
  have w036730 : w178629 := r.w036730 e.hL2 e.w643367 e.w828501 e.w057649 e.w051665 e.w751528 e.w207139 e.w717386
  have w467576 := w319718 go e.w556812 e.w860498 e.w686387 e.w849527 w214391 w728376 w211875 w752217 w439390 w036730
  ⟨w321474, w467576⟩

end w228282.w468798
end
end

