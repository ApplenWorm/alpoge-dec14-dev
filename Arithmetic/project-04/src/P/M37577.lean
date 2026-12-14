import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma w490174 (ξ : v506607 1) : v749107 (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def v467792 (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / v333875 π s (π z)

private def w271195 (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def v929462 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : w166840 X 1) (π : Z → X)
    (τ : Fin C.v957260 → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.v957260, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma w164505 {c : T → T → ℝ} (hc : w604492 c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = w938861 c r b β - c b β := by unfold w938861; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma w147666 (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ v467792 π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma w542947 {c : T → T → ℝ} (hc : w604492 c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (w164505 hc _ _ _) (hp0 h)

private lemma w778178 {c : T → T → ℝ} (hc : w604492 c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    w271195 c t₀ b' β p - w271195 c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold w271195
  rw [← (w542947 hc t₀ b' β hp hp0).tsum_sub (w542947 hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma w372601 {C : w166840 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : w736986 G C π c s L) (hL : w624356) (hC : w632617) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : w359631 (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (v463997 κ (w987722 fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, v467792 (G := G) π s (τ t) = w987722 (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (v467792 (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, w681908⟩ := hL X Z G C π hD.w946033 hD.principal
  obtain ⟨-, -, -, w887369⟩ := w681908 O τ hτ
  obtain ⟨hf, w446516⟩ := w887369 s L hD.w060921 hD.cont
  have w335641 : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨w976298, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (v749107 t) (π (τ t)) ⟨w976298, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z w976298 hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, w850081, -⟩ := hC G O _ hf w335641
  have heq : ∀ t ∈ O, v467792 (G := G) π s (τ t) = w987722 (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [v467792, w987722, w446516 t ht]
  exact ⟨w850081, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma w135594 {C : w166840 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : w736986 G C π c s L) (hL : w624356) (hC : w632617) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (v467792 (G := G) π s z) 1 := by
  obtain ⟨-, -, -, w205301, -⟩ := hL X Z G C π hD.w946033 hD.principal
  obtain ⟨O, τ, hτ, hO, w445545⟩ := w205301 z hz
  have := ((w372601 hD hL hC hτ).2 _ hO).2
  rwa [w445545] at this

private lemma w777262 {C : w166840 X 1} {π : Z → X} (hP : v431334 G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    v467792 π s (g • z) (g * h) = v467792 π s z h := by
  simp only [v467792, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma w781922 {C : w166840 X 1} {π : Z → X} (hP : v431334 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.v957260 → ℂ → Z} (hτ : ∀ k, w359631 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.v288850 (v749107 t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.v957260), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (w490174 _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma w068554 {C : w166840 X 1} {π : Z → X} (hP : v431334 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.v957260 → ℂ → Z} (hτ : ∀ k, w359631 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.v288850 (v749107 t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.v957260} (hg : g • τ k (C.p (π z) 0) = z) :
    v929462 G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.v957260, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold v929462
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have w976298 := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z w976298 e₂
  rw [huniq g' hq, huniq g hg]

theorem w598396 : w254611 := by
  intro _ hL hC w204088 X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, w681908⟩ := hL X Z G C π hD.w946033 hD.principal
  have hopen : IsOpen (v852754 C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ v852754 C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ v852754 C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := w204088 _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have w432456 : ∀ x ∈ C.Ω, C.p x 0 ∉ v852754 C := fun x hx h => by
    change MvPolynomial.eval (v749107 (C.p x 0)) C.Δ = 0 at h
    rw [w490174] at h
    exact hD.w946033.2.1 x hx h
  have hloc : ∀ t ∉ v852754 C, ∃ A : Finset {t // t ∉ v852754 C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, w000881⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, w000881⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * w271195 c t₀ b (v929462 G C π (τ i) t₀ z) (v467792 (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, w000881⟩ := hloc _ (w432456 _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := w781922 hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := w068554 hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : v929462 G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        w068554 hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold w271195
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, w777262 hD.principal, mul_smul, hD.w475532]
    · rw [w000881.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, w000881⟩ := hloc _ (w432456 _ hz)
    have h1 := w000881.self_of_nhds
    have hs := w135594 hD hL hC hz
    have hs0 := w147666 (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, w778178 hD.w292255 _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have w404194 := w372601 hD hL hC hτ'
    obtain ⟨w528381, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have w721131 : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ v852754 C := by
      have := w432456 _ w528381
      rwa [w721131 t₁ ht₁] at this
    obtain ⟨A, hA, hcd, w000881⟩ := hloc t₁ hr
    have w220495 : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => w271195 c t₀ b (v929462 G C π (τ i) t₀ (τ' t)) (v467792 (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨w528381, hp₁⟩
      obtain ⟨-, -, w119278, -⟩ := w681908 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := w119278 O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => w164505 hD.w292255 _ _ _
      refine ((w404194.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw w322930 hwi
      have hc := w721131 w w322930
      rw [w068554 hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (w404194.2 w w322930).1]
      rfl
    have w597734 : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        w271195 c t₀ b (v929462 G C π (τ i) t₀ (τ' t)) (v467792 (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * w271195 c t₀ b (v929462 G C π (τ i) t₀ (τ' t)) (v467792 (G := G) π s (τ' t)) := by
      filter_upwards [w000881, hO.mem_nhds ht₁] with w hw w322930
      rw [w721131 w w322930]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (w220495 i hi)).congr_of_eventuallyEq w597734

end w439130.w705092.Order
