import P.M66415
import P.M13928
import P.M21607
import P.M43411

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X]

private def w190507 {N r : ℕ} (U : w166840 X N) (ξ : Fin r → v506607 N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (w142498 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + w142498 (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma w635371 {N : ℕ} (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w138283 {N : ℕ} (v ξ : v506607 N) : w142498 (v - ξ) ≤ 2 * w142498 v + 2 * w142498 ξ := by
  unfold w142498
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma w622393 {N : ℕ} (v ξ : v506607 N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (w142498 (v - ξ) + t) / (1 + w142498 v + t) := by
  have := w635371 (v - ξ); have := w635371 v
  positivity

private lemma w429151 {N : ℕ} (v ξ : v506607 N) {t : ℝ} (ht : 0 ≤ t) :
    (w142498 (v - ξ) + t) / (1 + w142498 v + t) ≤ w142498 (v - ξ) + t := by
  have := w635371 (v - ξ); have := w635371 v
  exact div_le_self (by positivity) (by linarith)

private lemma w611502 {N : ℕ} (v ξ : v506607 N) {t : ℝ} (ht : 0 ≤ t) :
    (w142498 (v - ξ) + t) / (1 + w142498 v + t) ≤ 2 + 2 * w142498 ξ := by
  have h0 := w635371 v; have h1 := w635371 ξ; have h2 := w138283 v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma w234554 {N r : ℕ} (U : w166840 X N) (ξ : Fin r → v506607 N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * w190507 U ξ e w) =
      ∏ j, ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold w190507
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2 := by have := w635371 (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma w944110 (hl : v602443) (hc : w624524) {N : ℕ} {U : w166840 X N} (hU : U.w169128) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.w418478 e ∧ e x₀ = 1 ∧ ∀ x ∈ U.v288850 (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, w029106⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.w998366 N X U hU
  have w123776 : U.w021741 ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, w245098, -⟩ := (hl.w329465 N X U hU).2 _ w123776
  exact ⟨f, w245098 f (Or.inr hf), hf1, w029106⟩

private lemma w376945 (hl : v602443) {N : ℕ} {U : w166840 X N} (hU : U.w169128) {f : X → ℂ}
    (hf : U.w418478 f) : U.w418478 fun x => 1 - f x := by
  obtain ⟨w724196, w633072, -⟩ := hl.w998366 N X U hU
  have h := (w633072 _ _ (w724196 (MvPolynomial.C 1)) ((w633072 _ _ (w724196 (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma w607377 (hl : v602443) {N : ℕ} {U : w166840 X N} (hU : U.w169128) (k : Fin N) (c : ℂ) :
    U.w418478 fun x => U.p x k - c := by
  obtain ⟨w724196, -⟩ := hl.w998366 N X U hU
  convert w724196 (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma w432511 (hl : v602443) {N : ℕ} {U : w166840 X N} (hU : U.w169128) :
    U.w418478 fun _ => (1 : ℂ) := by
  obtain ⟨w724196, -⟩ := hl.w998366 N X U hU
  simpa using w724196 (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma w142580 {N : ℕ} (U : w166840 X N) (ξ : v506607 N) (e : X → ℂ) (x : X) :
    v728589 (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      w142498 (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold v728589 w142498
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma w068474 {N : ℕ} (U : w166840 X N) (e : X → ℂ) (x : X) :
    v728589 (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + w142498 (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold v728589 w142498
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma w972095 (hl : v602443) {N r : ℕ} {U V : w166840 X N} {J : X → ℂ} (hU : U.w712291)
    (hUV : U.w575226 V J) (ξ : Fin r → v506607 N) (e : Fin r → X → ℂ) (he : ∀ j, U.w418478 (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < w142498 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.v414791 (w190507 U ξ e) := by
  have hV : V.w169128 := hUV.1
  have w245098 : ∀ f, U.w418478 f → V.w418478 f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, w081924, -⟩ := hl.w998366 N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.w026923 (B j)) → V.w026923 fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.w026923 (fun a b ha hb => w081924 a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (w142498 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + w142498 (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using w245098 _ (w376945 hl hU.1 (he j))
      · simpa using w245098 _ (w607377 hl hU.1 k (ξ j k))
    · rw [w142580]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using w245098 _ (w432511 hl hU.1)
      · simpa using w245098 _ (w376945 hl hU.1 (he j))
      · simpa using w245098 _ (w607377 hl hU.1 k 0)
    · rw [w068474]; exact ⟨by have := w635371 (U.p x); positivity, rfl⟩
  · funext x
    simp [w190507, Finset.sum_sub_distrib]

private lemma v572746 {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma w018588 (hl : v602443) {n r : ℕ} {U : w166840 X (n + 1)} (hU : U.w712291) (x : Fin r → X) :
    ∃ V : w166840 X (n + 1), U.w575226 V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨w724196, -⟩ := hl.w998366 (n + 1) X U hU.1
  have w407867 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => v572746 0 _
  have w905047 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 w407867
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact w905047 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.w793227 (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have w795580 : 0 < U.v957260 := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.v288850 ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.w418478 fun y => MvPolynomial.eval (U.p y) P := w724196 P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.w456633 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma w557297 {m : ℕ} (U : w166840 X m) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem w254974 : w263455 := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => w944110 hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := w018588 hl hU x
  set ξ : Fin r → v506607 (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, w976298, _⟩, _⟩ := hUV
    rw [w976298]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := w635371 (U.p w - ξ j)
    have w918091 := sq_nonneg ‖1 - e j w‖
    have h1 : w142498 (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have w683248 : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have w977828 : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, w683248⟩ hwx
      rw [w977828] at h5
      exact one_ne_zero h5
  have hML := (hl.w998366 _ _ U hU.1).2.2.2.2.2.2.2.2
  have w436837 := hl.change _ _ U V 1 hU hUV
  have hint := w972095 hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, w190507 U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have w646187 : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        w234554 U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (w622393 _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * w142498 (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (w622393 _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (w622393 _ _ (sq_nonneg _)) (w611502 _ _ (sq_nonneg _)) _)
    have w118556 : f ∈ (V.pull id).v832321 (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * w142498 (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := w436837.2.2.2 X id 1 (w557297 U)
    obtain ⟨-, w855606, -, -⟩ := hcont (Λ ∘ id) w646187
    obtain ⟨g, hg, hgf⟩ := w855606 f w118556
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, w536982, ⟨h, hh, w976298, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.w793227 _ _ U hU.1
      obtain ⟨w, hw⟩ := w536982
      have hw' := hw
      rw [w976298] at hw'
      rw [w976298]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * w142498 (ξ j)) ^ μ
    refine w169365.w492222 hl.w793227 hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 w646187
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (w622393 _ _ (sq_nonneg _)) _
    have h1 : ((w142498 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + w142498 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (w142498 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (w622393 _ _ (sq_nonneg _)) (w429151 _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (w622393 _ _ (sq_nonneg _)) (w611502 _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [w635371 (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((w142498 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + w142498 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((w142498 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + w142498 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((w142498 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (w635371 _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (w142498 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have w197234 : V.w169128 := hUV.1
    have w636878 : V.v372544 π d := (w436837.2.2.2 X' π d hπ).1
    have w170526 := hl.cover _ _ _ V π d w197234 w636878
    have w899486 := hl.cover _ _ _ U π d hU.1 hπ
    have w123776 : V.w021741 (L + (μ : ℝ) • w190507 U ξ e) := by
      refine Submodule.add_mem _ (w436837.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', w808111⟩ := hint
      rw [w808111]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine w458286.w591077 hl hT hU hUV x hxU π d μ hπ hL (w170526.2.2.2.2.2.1 _ w123776) ?_
    intro f hf w307406
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have w159939 := (hl.w998366 _ _ (U.pull π) w899486.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.v288850 (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra w713276
      rw [(he j).2.2 (π w) hw w713276] at h1
      exact zero_ne_one h1
    obtain ⟨C, w155199⟩ := w410736.w743405 hl.w793227 w899486.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => w899486.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w w192477 hj hwk hk => hx ((hsep j w ⟨w192477.1, w192477.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (w159939 _ (w899486.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => w307406 j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (w155199 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [w234554 U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end w439130.w705092.Core
