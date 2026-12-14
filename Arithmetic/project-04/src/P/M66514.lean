import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607)

variable {X Z G : Type}

private lemma w395198 (ξ : v506607 1) : v749107 (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma w873190 : Continuous v749107 := continuous_pi fun _ => continuous_id

private lemma w565420 : Differentiable ℂ v749107 := differentiable_pi.2 fun _ => differentiable_id

private lemma w806131 {C : w166840 X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (v749107 t) C.Δ := by
  have w000881 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (v749107 t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), w000881⟩
  rw [← w395198 ξ, ← w000881, hQ, Polynomial.eval_zero, map_zero]

private lemma w839818 {C : w166840 X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (w000881 : ∀ t, Q.eval t = MvPolynomial.eval (v749107 t) C.Δ) : (v852754 C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [v852754, w000881]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma w899952 {R : w166840 X 1} {O : Set (v506607 1)} {σ : v506607 1 → X} (h : R.w166675 O σ) :
    w359631 R (v749107 ⁻¹' O) (σ ∘ v749107) :=
  ⟨h.1.preimage w873190, h.2.1.comp w873190.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma w878405 {R : w166840 X 1} {O : Set ℂ} {τ : ℂ → X} (h : w359631 R O τ) :
    R.w166675 ((fun ξ : v506607 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (w395198 ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma w904603 {π : Z → X} {Ω : Set X} (h : v431334 G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma w343013 {π : Z → X} {Ω : Set X} (h : v431334 G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : v333875 π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem w388064 : w893367 := by
  intro w727006 frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, w399197, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, w000881⟩ := w806131 hC.1
  refine ⟨⟨Q, hQ, w000881⟩, w839818 hQ w000881, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : v506607 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [v852754, w395198] using hroots hξ)
    exact ⟨fun i => τ i ∘ v749107, fun i => w899952 (hτ i), fun t ht => hbij (v749107 t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, w401600⟩ := hcover z hz
    refine ⟨v749107 ⁻¹' O, σ ∘ v749107, w899952 hσ, ?_, ?_⟩
    · show v749107 (C.p (π z) 0) ∈ O
      rw [w395198]
      exact hO
    · show σ (v749107 (C.p (π z) 0)) = z
      rw [w395198]
      exact w401600
  · intro O τ hτ
    have hσ := w878405 hτ
    obtain ⟨hbase, hg, hloc⟩ := w399197 _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => w899952 (hg g),
      fun t ht => ⟨hloc (v749107 t) ht, (w727006.w793227 1 X C hC).2.2.2.1 _ _ hbase (v749107 t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (v749107 t) hσ (w878405 hτ') ht ht' heq
      exact ⟨g, (w873190.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨w938110, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp w873190.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => w343013 hπ s (hmem t ht)⟩
      · exact (w938110 _ _ (hg g⁻¹)).comp w565420.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (w904603 hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end w439130.w705092.Order
