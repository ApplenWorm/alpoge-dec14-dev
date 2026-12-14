import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

private theorem w437976 {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.v179057 φ ⊆ U.v179057 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold w166840.v296260
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma w557297 {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) : U.v372544 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma w659267 {N : ℕ} (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w944152 {X : Type} {N : ℕ} (U : w166840 X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (w659267 _))

private lemma w561276 (l : v602443) {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) (hU : U.w169128)
    {φ ψ : X → ℝ} (hψ : U.w021741 ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.v179057 φ) ≤ dim (U.v179057 ψ) := by
  have := ((l.w329465 _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (w437976 U h))

private lemma w403280 {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, w344415⟩ := (h.and ha').exists
  linarith

private lemma w836435 (l : v602443) (w421679 : w048809) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : w166840 X N) (hW : W.w712291) {ψ P Q : X → ℝ} (hψ : W.w021741 ψ) (hP : W.w021741 P) (hQ : W.w021741 Q)
    (hP0 : ∀ x, 0 ≤ P x) (w307765 : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.v832321 (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.v179057 (s • (ψ + ε • Q))) ≤ dim (W.v179057 (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with w262948
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have w846707 : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have w304552 : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one w846707
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [w262948]
    field_simp
  have w960052 : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right w304552.le ha, mul_nonneg w846707 ha]
  have w857782 : W.w021741 (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have w874779 : W.w021741 (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have w944431 : W.w021741 (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (w421679 N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (w557297 W) w857782 w874779 hg hg0).1
  refine hmul.trans (w561276 l W hW.1 w944431 fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (w307765 x), mul_le_mul_of_nonneg_right w960052 (hP0 x)]

private lemma w465016 (l : v602443) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : w166840 X (n + 1))
    (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.v179057 (s • (φ + ε • V.α))) ≤ dim (U.v179057 (s • (φ + δ • U.α)))) :
    V.w907786 φ ≤ U.w907786 φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold w166840.w907786
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, w000881⟩ := h δ δ.2
  have w964850 : U.w021741 U.α := Submodule.subset_span (l.w998366 _ X U hU).2.2.2.2.2.2.1
  have w123776 : U.w021741 (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ w964850)
  obtain ⟨C, hC⟩ := ((l.w329465 _ X U hU).2 _ w123776).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine w403280 ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [w000881, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.v179057 (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.v179057 (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma w644810 (l : v602443) {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) (hU : U.w169128) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + w142498 (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.w998366 N X U hU).1 U.Δ
  have w821773 : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans w821773, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + w142498 (U.p x) := le_add_of_nonneg_right (w659267 _)
  have hP0 : 0 ≤ 1 + w142498 (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans w821773) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + w142498 (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ w821773 (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans w821773) _)
    _ = (max 1 C₀ * (1 + w142498 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma w065336 (l : v602443) {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) (hU : U.w169128)
    {f : X → ℂ} (hf : U.w418478 f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, w215285, hC₁⟩ := w644810 l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + w142498 (U.p x) := add_nonneg zero_le_one (w659267 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + w142498 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + w142498 (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma w710704 (l : v602443) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : w166840 X n) (J : X → ℂ)
    (hU : U.w169128) (hUV : U.w575226 V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.v832321 ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, w976298, hpf⟩, w929247, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := w065336 l U hU hh
  choose a ha using fun i => w065336 l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C w819175 hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.w750543 fun x => MvPolynomial.eval (U.p x) U.Δ := (w929247 _ ((l.w998366 n X U hU).1 U.Δ)).1
  have w223575 : V.w750543 h := (w929247 h hh).1
  have w235412 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [w976298] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (w223575 O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [w976298] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + w142498 (U.p x) := add_pos_of_pos_of_nonneg one_pos (w659267 _)
    have hQ : 0 < 1 + w142498 (V.p x) := add_pos_of_pos_of_nonneg one_pos (w659267 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, w166840.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have w277002 : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + w142498 (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + w142498 (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + w142498 (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold w772194.w142498
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + w142498 (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + w142498 (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add w277002 (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + w142498 (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ w235412.1)) w235412.2 this

theorem w726122 : w043976 := by
  intro l _ w421679 _ w118515 n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have w005232 := l.change (n + 1) X U V J hU hUV
  have hV : V.w712291 := w005232.1
  have w121407 : ∀ ψ, U.w021741 ψ → V.w021741 ψ := w005232.2.2.1
  have hcov := w005232.2.2.2 X id 1 (w557297 U)
  have w723120 := l.w998366 (n + 1) X U hUs
  have w760453 := l.w998366 (n + 1) X V hV.1
  have w964850 : U.w021741 U.α := Submodule.subset_span w723120.2.2.2.2.2.2.1
  have w536571 : V.w021741 V.α := Submodule.subset_span w760453.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.w021741 ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (w723120.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.w021741 ψ → dim (V.v179057 ψ) = dim (U.v179057 ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.w021741 (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ w964850))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := w710704 l U V J hUs hUV
    refine w465016 l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, w000881⟩ := w836435 l w421679 V hV (w121407 φ hφ) (w121407 _ w964850) w536571 (w944152 U)
      (w944152 V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, w000881.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (w118515 n X V U.α hV (w121407 _ w964850)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine w465016 l V U hV.1 (w121407 φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, w000881⟩ := w836435 l w421679 V hV (w121407 φ hφ) w536571 (w121407 _ w964850) (w944152 V)
      (w944152 U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, w000881.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, w976298, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, w029106⟩
      have w002990 : U.w021741 ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ w002990)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 w029106
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [w976298] at hx
        exact hx.1
      have hgV : V.w750543 g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have w785401 : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have w793227 := l.w793227 (n + 1) X U hUs
        have hclo := (w793227.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, w785401, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have w270960 : ContinuousOn h U.Ω := w793227.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, w136205⟩ := continuousOn_iff'.1 w270960 {0}ᶜ isOpen_compl_singleton
        have w235412 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [w976298] at hx₀
          exact hx₀
        have w599401 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨w235412.2, w235412.1⟩
          rw [w136205] at this
          exact this.1
        obtain ⟨y, w500833, hyU, hy⟩ := mem_closure_iff.1 (hclo w235412.1) t ht w599401
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨w500833, hyU⟩
          rw [← w136205] at this
          rw [w976298]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end w439130.w705092.v262492
