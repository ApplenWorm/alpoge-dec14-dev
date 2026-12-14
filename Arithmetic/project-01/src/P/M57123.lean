import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w198543

noncomputable section

open Filter Topology

abbrev w117315 (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma w618743 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma w229582 {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using w618743 B.toLinearMap x

lemma w595349 {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma w680361 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : w117315 r p N) :
    AnalyticAt ℂ (fun w : w117315 r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : w117315 r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (w595349 i _).comp ((w229582 A _).comp h1)

lemma w060417 {N : ℕ} (t : Fin N → ℂ) : w580284 0 t = t := by
  funext i
  simp [w580284]

abbrev w550267 (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def w422626 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : w117315 r p N) :
    Option (w550267 r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def w564158 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (w550267 r p N k) → ℂ) :
    w117315 r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma w200094 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : w117315 r p N) : w422626 A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma w680801 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : w117315 r p N) : w564158 A k (w422626 A k hk w) = (w.1, w.2.1, A.symm (w580284 k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [w422626, w580284, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma w944557 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    w564158 (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (w626790 N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (w626790 N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, w626790]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, w626790]

lemma w092421 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    w422626 A k hk (0 : w117315 r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [w422626]

lemma w795673 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    w564158 (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma w520664 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : w117315 r p N) : AnalyticAt ℂ (w422626 A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => w422626 A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => w422626 A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : w117315 r p N => A w.2.2 ⟨k, hk⟩) x
    exact w680361 A _ x
  · show AnalyticAt ℂ (fun w : w117315 r p N => w.1 a) x
    exact (w595349 a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : w117315 r p N => w.2.1 b) x
    exact (w595349 b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : w117315 r p N => A w.2.2 i.1) x
    exact w680361 A _ x

lemma w869185 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (w550267 r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => w564158 (r := r) (p := p) A k v) v0 := by
  simp only [w564158]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => w595349 _ _
  · exact AnalyticAt.pi fun b => w595349 _ _
  · refine (w229582 A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact w595349 _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact w595349 _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma w909040 (hW : w283145) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : w117315 r p N → ℂ) (hP : AnalyticAt ℂ P 0) (w513159 : w153461 A k P)
    (w706694 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (w626790 N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : w117315 r p N → ℂ, AnalyticAt ℂ g 0 → w153461 A k g →
      ∃ (h : w117315 r p N → ℂ) (R : Fin μ → w117315 r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ w153461 A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have w472461 : analyticOrderAt
      (fun u : ℂ => (P ∘ w564158 A k) (fun o : Option (w550267 r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply w706694
    filter_upwards [h] with u hu
    simpa [w944557] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp w472461
  refine ⟨μ, fun g hg hgd => ?_⟩
  have w556777 : AnalyticAt ℂ (P ∘ w564158 A k) 0 := hP.comp_of_eq (w869185 A k 0) (w795673 A k)
  have w854799 : AnalyticAt ℂ (g ∘ w564158 A k) 0 := hg.comp_of_eq (w869185 A k 0) (w795673 A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (w550267 r p N k) (P ∘ w564158 A k) μ w556777 hμ.symm (g ∘ w564158 A k) w854799
  have w857782 : Tendsto (w422626 A k hk) (𝓝 (0 : w117315 r p N)) (𝓝 0) := by
    have := (w520664 A k hk (0 : w117315 r p N)).continuousAt.tendsto
    rwa [w092421] at this
  have heq1 := heq.comp_tendsto w857782
  have hs : AnalyticAt ℂ (fun w : w117315 r p N => fun y => w422626 A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (w595349 (some y) _).comp (w520664 A k hk 0)
  refine ⟨h ∘ w422626 A k hk, fun i w => R i (fun y => w422626 A k hk w (some y)),
    hh.comp_of_eq (w520664 A k hk 0) (w092421 A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [w092421])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => w422626 A k hk w (some y)) =
      R i (fun y => w422626 A k hk (w.1, w.2.1, A.symm (w580284 (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (w580284 (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [w580284]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, w513159] with w h1 h2 h3
    simp only [Function.comp_apply, w680801, w200094] at h1
    rw [h2, h1, ← h3]
    rfl

def w265716 {r p N s : ℕ} (P : Fin s → w117315 r p N → ℂ) (g : w117315 r p N → ℂ) : Prop :=
  ∃ H : Fin s → w117315 r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma w265716.congr {r p N s : ℕ} {P : Fin s → w117315 r p N → ℂ} {g g' : w117315 r p N → ℂ}
    (h : w265716 P g) (e : g =ᶠ[𝓝 0] g') : w265716 P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma w265716.v665726 {r p N s : ℕ} {P : Fin s → w117315 r p N → ℂ} : w265716 P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma w265716.add {r p N s : ℕ} {P : Fin s → w117315 r p N → ℂ} {g1 g2 : w117315 r p N → ℂ}
    (h1 : w265716 P g1) (h2 : w265716 P g2) : w265716 P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, w119855, e1⟩ := h1
  obtain ⟨H2, w775326, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (w119855 j).fun_add (w775326 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma w265716.v731108 {r p N s : ℕ} {P : Fin s → w117315 r p N → ℂ} {a g : w117315 r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : w265716 P g) : w265716 P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma w265716.gen {r p N s : ℕ} (P : Fin s → w117315 r p N → ℂ) (w271445 : Fin s) : w265716 P (P w271445) :=
  ⟨fun j _ => if j = w271445 then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma w265716.v078602 {r p N s : ℕ} {P : Fin s → w117315 r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → w117315 r p N → ℂ) (h : ∀ i, w265716 P (g i)) : w265716 P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, w265716 P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (w265716.v665726 : w265716 P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma w063671 (hW : w283145) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → w117315 r p N → ℂ) (hT : w398255 A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → w117315 r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : w117315 r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → w117315 r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ w153461 A k (φ γ)) ∧
        w265716 P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [w060417]
    · exact w265716.v665726.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro w099518
    have w387794 : k < s := by omega
    have w844260 : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, w217862⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := w909040 hW A k w844260 (P ⟨k, w387794⟩) (hT.2 ⟨k, w387794⟩).1
      (hT.2 ⟨k, w387794⟩).2.1 (hT.2 ⟨k, w387794⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, w844260⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((w680361 A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := w217862 Φ hΦ
    choose hq R w504241 hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : w265716 P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, w844260⟩) ^ (i : ℕ))) := by
      refine w265716.v078602 _ fun γ => w265716.v731108 (hM γ) ?_
      refine (w265716.v731108 (w504241 γ) (w265716.gen P ⟨k, w387794⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, w844260⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, w844260⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, w844260⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, w844260⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem w960410 (hW : w283145) : w805531 := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, w217862⟩ := w063671 hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := w217862 Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma w351383 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma w326470 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun w085426 : Fin n × Fin n => F w085426.1 w085426.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun w085426 : Fin n × Fin n => F w085426.1 w085426.2 w) i).symm
  have w990265 : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun w085426 : Fin n × Fin n => F w085426.1 w085426.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [w990265]
  exact w351383 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun w085426 w => F w085426.1 w085426.2 w) x
    (fun w085426 => hF w085426.1 w085426.2)

open Matrix in
theorem w404993 (h4 : w805531) : w849782 := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, w217862⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := w217862 (fun _ => 1) analyticAt_const
  choose φ H hφ hH w284278 using fun γ => w217862 (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨w326470 φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have w264725 : ∀ᶠ w in 𝓝 (0 : w117315 r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (w580284 s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact w264725.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr w284278] with w hw1 w777156 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, w777156 γ]
      simp [hP]
    have w557112 : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have w000881 : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact w557112
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at w000881
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact w000881

theorem w332211 (hW : w283145) : w849782 := w404993 (w960410 hW)

end

end w211692.F.w198543
