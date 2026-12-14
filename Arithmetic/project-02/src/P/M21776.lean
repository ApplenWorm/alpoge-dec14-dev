import P.M17190

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w403929 {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, w053627, w578897⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have w306636 : (0 : ℝ) < k := by exact_mod_cast w578897
  have w689284 : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w689284 hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right w053627 (pow_pos w306636 _)
  linarith

private lemma w284106 {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma w205460 {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have w428092 : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => w428092 ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma w852067 (hL : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U : w166840 X n} (hU : U.w169128)
    {h : X → ℂ} (hh : U.w418478 h) (k : ℕ) : U.w418478 (h ^ k) := by
  obtain ⟨w724196, w633072, -⟩ := hL.w998366 n X U hU
  induction k with
  | zero =>
    have := w724196 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (w633072 _ _ ih hh).2

private lemma w994001 (hL : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : w166840 X n}
    {J : X → ℂ} (hU : U.w712291) (hUV : U.w575226 V J) {f : X → ℂ} (hf : U.w750543 f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (w579418 : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, w691811, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, w759487, -⟩ := hL.w793227 n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have w005232 := (w759487 hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [w691811] at hx₀
  obtain ⟨w310719, w553681⟩ := hx₀
  have w000881 : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ w310719).eventually_ne w553681
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := w005232 w310719
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((w000881.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (w579418 y (by rw [w691811]; exact ⟨hy.1, hgy⟩))

private lemma w453979 {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have w462571 := pow_le_pow_left₀ ha hb k
  have w344415 : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, w344415, ← pow_mul, mul_assoc]
    _ ≤ _ := w462571
    _ = _ := by ring

private lemma w845761 (hL : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : w166840 X n}
    {J : X → ℂ} (hU : U.w712291) (hUV : U.w575226 V J) {ψ : X → ℝ} (hψ : U.w021741 ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.w418478 h) (w767044 : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.v832321 ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + w142498 (V.p x)) ^ k)) :
    dim (U.v832321 ψ) ≤ dim (V.v832321 ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, w691811, -⟩, w245098, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [w691811] at hx; exact hx.1
  obtain ⟨w724196, -⟩ := hL.w998366 n X U hUs
  obtain ⟨-, w442356, w216818, -, w217023, -, w360545, -⟩ := hL.w998366 n X V hVs
  obtain ⟨-, w383449⟩ := hL.w329465 n X U hUs
  obtain ⟨-, w359748⟩ := hL.w329465 n X V hVs
  obtain ⟨-, -, w477261, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.w418478 (P * (h ^ k)⁻¹) :=
    (w442356 _ _ (w245098 _ (w724196 _))
      (w217023 _ (w245098 _ (w852067 hL hUs hh k)) fun x hx => pow_ne_zero _ (w767044 x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (w767044 x hx)))
  have w121407 : V.w021741 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span w360545)
  apply w205460 (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (w359748 _ w121407).2.1
  · intro σ hσ
    have w153245 : U.w418478 σ := (w383449 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (w216818 _ _ (w442356 _ _ hm (w245098 _ w153245)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (w767044 x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + w142498 (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, w166840.α, Real.exp_log (by
          have := w584610 (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf w286934
    have hfA : f ∈ U.v832321 ψ := (w477261 ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, w423434, -⟩ := hfA
    refine w994001 hL hU hUV hfhol w423434 fun x hx => ?_
    have := congrFun w286934 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem w006110 : w965453 := by
  intro hL _ w285656 w634611 _ w920747 w432370 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, w248438, -⟩ := hL.w998366 (n + 1) X U hUs
  have w997227 : U.w021741 U.α := Submodule.subset_span w248438
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := w584610 (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have w098170 : U.w021741 φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ w997227)
  obtain ⟨E, c, hdom⟩ := w432370 (n + 1) X U φ' hUs w098170
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have w005232 : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have w377836 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have w308160 : 0 < l := by exact_mod_cast w377836
  obtain ⟨r, W, hW, w840454⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.v832321 ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.w907786 φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := w634611 n X U φ hU hφ
    rw [← hhom l w377836]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have w450980 := (w285656 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine w403929 (n := n) hD ((w450980.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, w578897⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k w578897) (by positivity)
  by_cases w547309 : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.w907786 φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine w284106 fun σ hσ => ?_
      have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := w840454 k w306636 σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : v728589 W x = 0 := by simp [w547309, v728589, w142498]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra w713276
          push Not at w713276
          have := mul_pos w713276 hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have w425725 : U.w021741 ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ w098170) (Submodule.smul_mem _ _ w997227)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', w975002, w190359⟩, w146983, w330637⟩ :=
    w920747 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU w425725 hW w547309
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, w691811, -⟩, -⟩ := hUV
    intro x hx
    rw [w691811] at hx
    exact hx.1
  refine ⟨V, l, w308160, ⟨⟨J, hUV⟩, h', ?_, w190359⟩, ?_⟩
  · obtain ⟨w938110, hoff, C, hC⟩ := w975002
    refine ⟨w938110, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right w005232 (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.w169128 := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.v832321 ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.v832321 ((k : ℝ) • V.α)) := by
      intro k hk
      have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
      refine w845761 hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ w098170)) E k w146983
        (fun x hx => (w330637 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := w840454 k w306636 σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => w453979 hk (norm_nonneg _) (norm_nonneg _)
        (w584610 _) (by have := w584610 (U.p x); linarith) (hC₁ x (hVU x hx)) (w330637 x hx).2⟩
    have w471838 := key V.v957260 (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.w329465 (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast w471838

end w439130.w705092.v262492
