import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace w228282.w404910

theorem w320114 {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Y} (hβ : ContinuousOn β D) {M : Set Y} (hM : ∀ w ∈ D, β w ∈ M) {𝒳 : Set (Set Y)}
    (hc : 𝒳.Countable) (w005232 : ∀ X ∈ 𝒳, ∀ y ∈ M, y ∈ closure X → y ∈ X) {w : κ → ℂ} (hw : w ∈ D)
    (hg : ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) :
    ∃ X ∈ 𝒳, ∃ V : Set (κ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ ∀ v ∈ V, β v ∈ X := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (hD.mem_nhds hw))
  set B := closedBall w (ε / 2) with hB
  have hBD : B ⊆ D := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).2
  have w873894 : ∀ x ∈ B, β x ∈ ⋃₀ 𝒳 := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).1
  haveI : Countable 𝒳 := hc.to_subtype
  let f : Option 𝒳 → Set (κ → ℂ) := fun o => o.elim (ball w (ε / 2))ᶜ fun X => B ∩ β ⁻¹' closure (X : Set Y)
  have hfc : ∀ o, IsClosed (f o) := by
    rintro (_ | X)
    · exact isOpen_ball.isClosed_compl
    · exact (hβ.mono hBD).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure
  have hfu : ⋃ o, f o = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ball w (ε / 2)
    · have hxB : x ∈ B := ball_subset_closedBall hx
      obtain ⟨X, hX, w912682⟩ := w873894 x hxB
      exact mem_iUnion.2 ⟨some ⟨X, hX⟩, hxB, subset_closure w912682⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  have w692779 := dense_iUnion_interior_of_closed hfc hfu
  obtain ⟨p, hp1, hp2⟩ := w692779.inter_open_nonempty (ball w (ε / 2)) isOpen_ball
    ⟨w, mem_ball_self (by linarith)⟩
  obtain ⟨o, hpo⟩ := mem_iUnion.1 hp2
  cases o with
  | none =>
    exfalso
    have := interior_subset hpo
    exact this hp1
  | some X =>
    refine ⟨X, X.2, interior (f (some X)) ∩ ball w (ε / 2), isOpen_interior.inter isOpen_ball, ⟨p, hpo, hp1⟩,
      fun v w573381 => hBD (ball_subset_closedBall w573381.2), fun v w573381 => ?_⟩
    have k := interior_subset w573381.1
    exact w005232 X X.2 (β v) (hM v (hBD k.1)) k.2

theorem v039636 {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    (w058356 : IsPreconnected D) {β : (κ → ℂ) → Y} {X : Set Y} {V : Set (κ → ℂ)} (hV : IsOpen V) (hVn : V.Nonempty)
    (w415589 : V ⊆ D) (w693917 : ∀ v ∈ V, β v ∈ X)
    (hloc : ∀ w ∈ D, w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} → ∀ᶠ u' in 𝓝 w, β u' ∈ X) :
    ∀ w ∈ D, β w ∈ X := by
  set E := {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} with hE
  have w897846 : IsOpen E := isOpen_setOf_eventually_nhds
  have w601425 : V ⊆ E := fun v w573381 => Filter.mem_of_superset (hV.mem_nhds w573381) fun u hu => w693917 u hu
  obtain ⟨v, w573381⟩ := hVn
  have hsub : D ⊆ E := w058356.subset_of_closure_inter_subset w897846 ⟨v, w415589 w573381, w601425 w573381⟩
    (fun w ⟨hw1, w503105⟩ => hloc w w503105 hw1)
  intro w hw
  exact (hsub hw).self_of_nhds

theorem w575620 {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∑ i ∈ u, f i t) s := by
  have e : (fun t => ∑ i ∈ u, f i t) = ∑ i ∈ u, f i := by
    funext t
    simp [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum u h

theorem w740486 {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∏ i ∈ u, f i t) s := by
  have e : (fun t => ∏ i ∈ u, f i t) = ∏ i ∈ u, f i := by
    funext t
    simp [Finset.prod_apply]
  rw [e]
  exact Finset.analyticOnNhd_prod u h

theorem w095599 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) : AnalyticOnNhd ℂ (fun t => (M t).det) s := by
  simp only [Matrix.det_apply]
  have : ∀ σ : Equiv.Perm (Fin n), AnalyticOnNhd ℂ (fun t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) s := by
    intro σ
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticOnNhd_const.mul (w740486 _ (fun i t => M t (σ i) i) fun i _ => h (σ i) i)
  exact w575620 _ (fun σ t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) fun σ _ => this σ

theorem w050963 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (hd : ∀ t ∈ s, (M t).det ≠ 0) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (M t)⁻¹ i j) s := by
  intro i j
  have e : ∀ t, (M t)⁻¹ i j = ((M t).det)⁻¹ * (M t).adjugate i j := fun t => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp only [e]
  refine ((w095599 M h).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  apply w095599
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticOnNhd_const
  · exact h a b

theorem w861955 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} {l m : Type} [Fintype m]
    (A : (κ → ℂ) → Matrix l m ℂ) (B : (κ → ℂ) → Matrix m (Fin n) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) s) (hB : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) s) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (A t * B t) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact w575620 _ (fun k t => A t i k * B t k j) fun k _ => (hA i k).mul (hB k j)

theorem w976008 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t => φ (M t)) s := by
  have e : ∀ t, φ (M t) = ∑ i, ∑ j, M t i j * φ (Matrix.single i j 1) := by
    intro t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [e]
  exact w575620 _ (fun i t => ∑ j, M t i j * φ (Matrix.single i j 1)) fun i _ =>
    w575620 _ (fun j t => M t i j * φ (Matrix.single i j 1)) fun j _ => (h i j).mul analyticOnNhd_const

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem w594659 {κ : Type} [Fintype κ] {G m : ℕ} {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ} (hβ : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D)
    (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (w617340 : w196953.det ≠ 0)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (w943557 : LinearIndependent ℂ Ξ)
    (w775088 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = w196953 ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    {w : κ → ℂ} (hw : w ∈ D) (w120671 : Φ 0 = β w)
    (hacc : w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}) :
    ∀ᶠ u in 𝓝 w, β u ∈ Φ '' D' := by
  classical
  set F : (κ → ℂ) → Matrix (Fin G ⊕ Fin G) (Fin G) ℂ := fun u => w196953⁻¹ ⬝ₘ Matrix.fromRows (β u) 1 with hF
  set P : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₁ with hP
  set Q : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₂ with hQ
  have w255361 : IsUnit w196953.det := isUnit_iff_ne_zero.2 w617340
  have w265332 : ∀ u, F u = Matrix.fromRows (P u) (Q u) := fun u => (Matrix.fromRows_toRows (F u)).symm
  have key : ∀ u (A k M : Matrix (Fin G) (Fin G) ℂ), β u = A →
      Matrix.fromRows A 1 ⬝ₘ k = w196953 ⬝ₘ Matrix.fromRows 1 M → P u * k = 1 ∧ Q u * k = M := by
    intro u A k M hA e
    have e2 : F u ⬝ₘ k = Matrix.fromRows 1 M := by
      have w033666 : F u ⬝ₘ k = w196953⁻¹ ⬝ₘ (Matrix.fromRows A 1 ⬝ₘ k) := by
        simp only [hF]
        rw [hA]
        exact Matrix.mul_assoc _ _ _
      rw [w033666, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w255361, Matrix.one_mul]
    rw [w265332, Matrix.fromRows_mul] at e2
    exact ⟨by simpa using congrArg Matrix.toRows₁ e2, by simpa using congrArg Matrix.toRows₂ e2⟩
  obtain ⟨w450000, -, w532320⟩ := w775088 0 h0
  have w037248 : Matrix.fromRows (Φ 0) 1 ⬝ₘ w450000 = w196953 ⬝ₘ Matrix.fromRows 1 0 := by simpa using w532320
  obtain ⟨w106157, w662433⟩ := key w (Φ 0) w450000 0 w120671.symm w037248
  have w898378 : (P w).det ≠ 0 := by
    have := congrArg Matrix.det w106157
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hFa : ∀ i j, AnalyticOnNhd ℂ (fun u => F u i j) D := by
    intro i j
    simp only [hF, Matrix.mul_apply]
    refine w575620 _ (fun k u => w196953⁻¹ i k * Matrix.fromRows (β u) 1 k j) fun k _ => analyticOnNhd_const.mul ?_
    cases k with
    | inl k => simpa using hβ k j
    | inr k => simp only [Matrix.fromRows_apply_inr]; exact analyticOnNhd_const
  have hPa : ∀ i j, AnalyticOnNhd ℂ (fun u => P u i j) D := fun i j => hFa (Sum.inl i) j
  have hQa : ∀ i j, AnalyticOnNhd ℂ (fun u => Q u i j) D := fun i j => hFa (Sum.inr i) j
  have w973545 : ContinuousAt (fun u => (P u).det) w := (w095599 P hPa w hw).continuousAt
  obtain ⟨δ, hδ, hBD, w907695⟩ : ∃ δ > 0, Metric.ball w δ ⊆ D ∧ ∀ u ∈ Metric.ball w δ, (P u).det ≠ 0 := by
    have h1 : ∀ᶠ u in 𝓝 w, (P u).det ≠ 0 := w973545.eventually_ne w898378
    have h2 : ∀ᶠ u in 𝓝 w, u ∈ D := hD.mem_nhds hw
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨δ, hδ, fun u hu => (hb u hu).2, fun u hu => (hb u hu).1⟩
  set B := Metric.ball w δ with hB
  have w439222 : ∀ i j, AnalyticOnNhd ℂ (fun u => (P u)⁻¹ i j) B :=
    w050963 P (fun i j => (hPa i j).mono hBD) w907695
  set w141995 : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => Q u * (P u)⁻¹ with w723505
  have w292498 : ∀ i j, AnalyticOnNhd ℂ (fun u => w141995 u i j) B :=
    w861955 Q (fun u => (P u)⁻¹) (fun i j => (hQa i j).mono hBD) w439222
  set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with w546845
  have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
  have w041251 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hL] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 w943557 c hc i
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L w041251
  have w193989 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
  have mem : ∀ u ∈ B, β u ∈ Φ '' D' → L (π (w141995 u)) = w141995 u := by
    rintro u - ⟨c, hc, w140745⟩
    obtain ⟨k, -, hk⟩ := w775088 c hc
    obtain ⟨h1, h2⟩ := key u (Φ c) k (∑ i, c i • Ξ i) w140745.symm hk
    have hk' : (P u)⁻¹ = k := Matrix.inv_eq_right_inv h1
    have e : w141995 u = L c := by
      simp only [w723505]
      rw [hk', h2, hL]
    rw [e, w193989]
  obtain ⟨z0, w534956, w069583⟩ : (B ∩ {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}).Nonempty :=
    mem_closure_iff.1 hacc B Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hH : ∀ u ∈ B, L (π (w141995 u)) = w141995 u := by
    intro u hu
    ext i j
    let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => (M - L (π M)) i j
        map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
        map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    have han : AnalyticOnNhd ℂ (fun u => φ (w141995 u)) B := w976008 w141995 w292498 φ
    have w579418 : (fun u => φ (w141995 u)) =ᶠ[𝓝 z0] 0 := by
      have h2 : ∀ᶠ u in 𝓝 z0, u ∈ B := Metric.isOpen_ball.mem_nhds w534956
      filter_upwards [w069583, h2] with u hu1 hu2
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mem u hu2 hu1, sub_self, Matrix.zero_apply]
    have k := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w δ).isPreconnected w534956 w579418 hu
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.sub_apply] at k
    exact (sub_eq_zero.1 k).symm
  set cf : (κ → ℂ) → (Fin m → ℂ) := fun u => π (w141995 u) with hcf
  have w089497 : w141995 w = 0 := by
    simp only [w723505]
    rw [Matrix.inv_eq_right_inv w106157, w662433]
  have w351557 : cf w = 0 := by simp only [hcf, w089497, map_zero]
  have w568790 : ContinuousAt w141995 w :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (w292498 i j w (Metric.mem_ball_self hδ)).continuousAt
  have hcc : ContinuousAt cf w := (LinearMap.continuous_of_finiteDimensional π).continuousAt.comp w568790
  have w000881 : ∀ᶠ u in 𝓝 w, cf u ∈ D' := hcc.preimage_mem_nhds (by rw [w351557]; exact hD'.mem_nhds h0)
  filter_upwards [w000881, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu1 hu2
  refine ⟨cf u, hu1, ?_⟩
  obtain ⟨k', -, hk'⟩ := w775088 (cf u) hu1
  have e1 : ∑ i, cf u i • Ξ i = w141995 u := by rw [← hL]; exact hH u hu2
  rw [e1] at hk'
  have w577635 : IsUnit (P u).det := isUnit_iff_ne_zero.2 (w907695 u hu2)
  have w694113 : Matrix.fromRows 1 (w141995 u) = F u ⬝ₘ (P u)⁻¹ := by
    rw [w265332, Matrix.fromRows_mul, Matrix.mul_nonsing_inv _ w577635]
  have e2 : w196953 ⬝ₘ Matrix.fromRows 1 (w141995 u) = Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹ := by
    rw [w694113]
    have w574061 : F u ⬝ₘ (P u)⁻¹ = w196953⁻¹ ⬝ₘ (Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹) := by
      simp only [hF]
      exact Matrix.mul_assoc _ _ _
    rw [w574061, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w255361, Matrix.one_mul]
  rw [e2] at hk'
  have w583709 : k' = (P u)⁻¹ := by simpa using congrArg Matrix.toRows₂ hk'
  have w747348 : Φ (cf u) * k' = β u * (P u)⁻¹ := by simpa using congrArg Matrix.toRows₁ hk'
  rw [w583709] at w747348
  have := congrArg (· * P u) w747348
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w577635] using this

end w228282.w404910
