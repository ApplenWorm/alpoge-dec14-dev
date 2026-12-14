import P.M71913
import P.M11525
import P.M92845

namespace w242173.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem w453199 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (w976298 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, w421579 (Ω u)) : AnalyticOnNhd ℂ (fun u => v384309 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold v384309
  refine w168680 hU (fun l => ?_) fun u hu => ?_
  · refine w617999.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (w976298 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := w054802 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((w976298 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), w305819.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact w803615 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem w706034 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (w976298 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, w421579 (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => w619250 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => w443008 (Ω u) (v749107 b) i) U := by
    intro i
    simp only [w443008, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (w976298 i j).mul_const _).add_const _
  unfold w619250
  refine AnalyticOnNhd.mul (w605986 hU ?_) (w453199 hU w976298 ?_ h)
  · refine w617999.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem w421579.w867373 (h : w421579 Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = w443008 Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := w443008 Ω
      map_add' := w479325
      map_smul' := fun c a => by
        rw [w371225]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : w443008 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← w892125]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [w443008, w040329] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [w443008, h2, w040329, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem w883849 (k : ℝ) (a b : V n) (F : V n → ℂ) :
    v159054 k a (v159054 k b F) = ex (k * sym b a) • v159054 k (a + b) F := by
  funext x
  simp only [v159054, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← w340837, ← w340837, w288558,
    w729545, add_assoc x]
  congr 2
  push_cast; ring

theorem w750543.v159054 (h : w421579 Ω) (hF : w750543 Ω k F) (b : V n) : w750543 Ω k (v159054 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (w040329 b.1 ⬝ᵥ z) + w040329 b.1 ⬝ᵥ w443008 Ω b)) * f (z + w443008 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (w617999.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.v159054]
    rw [e, w479325, ← mul_assoc, ← mul_assoc, ← w340837, ← w340837]
    congr 2
    rw [Prod.fst_add, w523211, add_dotProduct, dotProduct_add, dotProduct_add,
      w080561 h.1 a b, w672494 a b]
    push_cast; ring

theorem w750543.v887515 (hF : w750543 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (w443008 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [w443008, w040329, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (w617999.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, w040329]; fun_prop

theorem w750543.add {G : V n → ℂ} (hF : w750543 Ω k F) (hG : w750543 Ω k G) : w750543 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem w750543.smul (hF : w750543 Ω k F) (c : ℂ) : w750543 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem w750543.v930846 (h : w421579 Ω) {k' : ℝ} {G : V n → ℂ} (hF : w750543 Ω k F) (hG : w750543 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.w867373
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have w741467 : f (w443008 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [w384488, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    w605986 isOpen_univ hg.differentiableOn
  have w000881 : g =ᶠ[nhds (w443008 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne w741467] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) w000881
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem w750543.v227210 (h : w421579 Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, w421579 (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, w750543 (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, w443008 (W i) (T i a) = M i *ᵥ w443008 Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    w750543 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.w867373
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (w040329 (T i a).1 ᵥ* M i) - (k : ℂ) • w040329 a.1
  have w573381 : ∀ a b, v a ⬝ᵥ w443008 Ω b =
      ∑ i, (l i : ℂ) * (w040329 (T i a).1 ⬝ᵥ w443008 (W i) (T i b)) - k * (w040329 a.1 ⬝ᵥ w443008 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ w443008 Ω b = v b ⬝ᵥ w443008 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [w573381, w573381, w080561 h.1 a b]
    simp only [fun i => w080561 (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (w443008 Ω a) = v a ⬝ᵥ w443008 Ω a := by
    intro a
    change _ = ∑ j, v a j * w443008 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (w617999.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← w087220, ← mul_assoc, ← w340837, hq, w573381]
    simp only [hM]
    congr 2
    ring

theorem w421579.w499379 (h : w421579 Ω) : w750543 Ω 1 (w385834 Ω) := by
  refine ⟨v384309 Ω, ?_, fun a => by simp [w385834]⟩
  have := w453199 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem w421579.w518426 (h : w421579 Ω) (l : (n → ℤ) × (n → ℤ)) :
    v159054 1 (w502884 l) (w385834 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • w385834 Ω := by
  funext a
  simp only [v159054, w385834, Pi.smul_apply, smul_eq_mul]
  rw [w479325, w387840 h.1, ← w204903, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← w340837, ← w340837, ← w340837]
  congr 2
  have e : w040329 (w502884 l).1 ⬝ᵥ w443008 Ω (w502884 l) =
      w040329 (w502884 l).1 ⬝ᵥ Ω *ᵥ w040329 (w502884 l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [w443008, dotProduct_add]; simp [w040329, w502884, dotProduct]
  rw [Prod.fst_add, w523211, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    w080561 h.1 a (w502884 l), w672494 a (w502884 l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem w932225 (a : V n) : w385834 Ω (-a) = w385834 Ω a := by
  simp only [w385834, w212936, w056601, Prod.fst_neg, w972734, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem w421579.w176660 (h : w421579 Ω) (m : ℕ) (a : V n) :
    v821038 m Ω a = ex (m ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)) • w619250 m Ω (w443008 Ω a) := by
  funext b
  simp only [v821038, w619250, v159054, w385834, Pi.smul_apply, smul_eq_mul]
  have e := w080561 h.1 ((m : ℝ) • a) (v749107 b)
  rw [w479325, ← mul_assoc, ← mul_assoc, ← w340837, ← w340837, Prod.fst_add,
    w523211, add_dotProduct, dotProduct_add, dotProduct_add, e,
    w672494 ((m : ℝ) • a) (v749107 b), w371225, Prod.smul_fst, w024670]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem w421579.w520184 (h : w421579 Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    v821038 m Ω (a + w502884 l) = ex (m ^ 2 * sym a (w502884 l)) • v821038 m Ω a := by
  funext b
  have e1 : (m : ℝ) • w502884 l = w502884 ((m : ℤ) • l) := by
    ext i <;> simp [w502884]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have w694113 := congrFun (h.w518426 ((m : ℤ) • l)) ((m : ℝ) • a + v749107 b)
  rw [e2, one_smul, ← e1] at w694113
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (v749107 b) (w502884 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • v749107 b = w502884 (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [w502884, v749107] <;> field_simp
      exact ⟨_, by rw [← w767514, this, w684247]⟩
  simp only [v821038, v159054, Pi.smul_apply, smul_eq_mul] at w694113 ⊢
  rw [← w694113, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← w340837,
    ← w340837]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← w347996 N, ← w340837]
  congr 1
  simp only [w729545, w767514, w314944,
    w672494 a (w502884 l), w672494 (v749107 b) (w502884 l)]
  have : (N : ℂ) = (m : ℂ) * (sym (v749107 b) (w502884 l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem w602049 : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [w502884] <;> field_simp

end w242173.K
