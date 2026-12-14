import P.M17190
import P.M02986

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

private def w205487 (n : ℕ) : Prop := ∀ (k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U : w166840 X n) (π : X' → X) (W : Fin r → X → ℂ), U.w169128 → U.v372544 π d → 0 < k → (∀ i, U.w750543 (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).v124024 ((U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))


private theorem w127737 (f : v506607 0 → ℂ) (O : Set (v506607 0)) : DifferentiableOn ℂ f O := by
  have hf : f = fun _ => f 0 := funext fun y => congrArg f (Subsingleton.elim y 0)
  rw [hf]
  exact differentiableOn_const _

private theorem w428693 {X : Type} {r : ℕ} {W : Fin r → X → ℂ} {x : X} (h : v728589 W x = 0) (i : Fin r) :
    W i x = 0 := by
  unfold v728589 w142498 at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖W j x‖)).1 h i (Finset.mem_univ i)
  simpa using this

private theorem w835805 : w205487 0 := by
  classical
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have w976298 : U.Ω.Finite := by
    have w423081 : U.v288850 0 = U.Ω := by
      ext x
      simp [w166840.v288850, Subsingleton.elim (U.p x) 0]
    rw [← w423081]
    exact hU.2.2.2 0
  set S : Finset X := w976298.toFinset.filter (fun x => v728589 W x ≠ 0) with hS
  have w310109 : ∀ x ∈ S, x ∈ U.Ω := fun x hx => by
    simp only [hS, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx.1
  have hr : r ≤ S.card := by
    have hli : LinearIndependent ℂ (fun i (x : S) => W i x) := by
      rw [Fintype.linearIndependent_iff] at hind ⊢
      intro g hg
      apply hind g
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hy : y ∈ U.Ω
      · by_cases hy' : v728589 W y = 0
        · simp [Set.indicator_of_mem hy, w428693 hy']
        · have hyS : y ∈ S := by simp [hS, hy, hy']
          have := congrFun hg ⟨y, hyS⟩
          simpa [Finset.sum_apply, Set.indicator_of_mem hy] using this
      · simp [Set.indicator_of_notMem hy]
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have w423081 : ∀ x : S, ∃ e : Fin d → X', Function.Injective e ∧ ∀ i, π (e i) = (x : X) := by
    intro x
    have h := hπ.2 (x : X) (w310109 x x.2)
    have hfin : (π ⁻¹' {(x : X)}).Finite := Set.finite_of_encard_eq_coe h
    have hcard : hfin.toFinset.card = d := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [h] at this
      exact_mod_cast this.symm
    let eqv := Finset.equivFinOfCardEq hcard
    refine ⟨fun i => (eqv.symm i).1, fun i j hij => eqv.symm.injective (Subtype.ext hij), fun i => ?_⟩
    exact hfin.mem_toFinset.1 (eqv.symm i).2
  choose e w775877 w487140 using w423081
  have w167635 : Function.Injective (fun p : S × Fin d => e p.1 p.2) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only at h
    have hxy : x = y := Subtype.ext (by rw [← w487140 x i, ← w487140 y j, h])
    subst hxy
    rw [w775877 x h]
  have hG : LinearIndependent ℂ (fun p : S × Fin d => fun z : X' => if z = e p.1 p.2 then (1 : ℂ) else 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have := congrFun hg (e q.1 q.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single q] at this
    · simpa using this
    · intro b _ hb
      split_ifs with h
      · exact absurd (w167635 h).symm hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ q) h
  let eqv := Fintype.equivFin (S × Fin d)
  refine ⟨Fintype.card (S × Fin d), fun j z => if z = e (eqv.symm j).1 (eqv.symm j).2 then 1 else 0, ?_,
    hG.comp _ eqv.symm.injective, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pow_zero, one_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right d hr
  intro j
  set p := eqv.symm j
  set z₀ := e p.1 p.2 with hz₀
  have w055838 : π z₀ = p.1 := w487140 p.1 p.2
  have w587802 : π z₀ ∈ S := by rw [w055838]; exact p.1.2
  refine ⟨fun O σ _ => w127737 _ O, fun z hz => ?_, ?_⟩
  · show (if z = z₀ then (1 : ℂ) else 0) = 0
    split_ifs with h
    · exact absurd (h ▸ w310109 _ w587802) hz
    · rfl
  set D := (U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z₀ with hD
  have w012884 : D ≠ ⊤ := by
    have hpos : 0 < v728589 (fun i => W i ∘ π) z₀ := by
      have h1 : v728589 W (π z₀) ≠ 0 := by
        have := w587802
        simp only [hS, Finset.mem_filter] at this
        exact this.2
      have h2 : 0 ≤ v728589 W (π z₀) := by unfold v728589 w142498; positivity
      exact lt_of_le_of_ne h2 (Ne.symm h1)
    simp only [hD, w166840.v434556]
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero ?_ ENNReal.ofReal_ne_top) ?_
    · exact (ENNReal.ofReal_pos.2 hpos).ne'
    · exact ENNReal.ofReal_ne_top
  have hbound : ∀ z, ‖(if z = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 * (U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z ≤
      if z = z₀ then D else 0 := by
    intro z
    by_cases h : z = z₀
    · subst h
      simp
      exact le_rfl
    · simp [h]
  unfold w166840.v296260
  calc (∫⁻ ξ, ∑' x : (U.pull π).v288850 ξ, ‖(if (x : X') = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 *
        (U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) x)
      ≤ ∫⁻ _ : v506607 0, D := by
        refine lintegral_mono fun ξ => ?_
        calc _ ≤ ∑' x : (U.pull π).v288850 ξ, (if (x : X') = z₀ then D else 0) :=
              ENNReal.tsum_le_tsum fun x => hbound x
          _ ≤ ∑' z : X', (if z = z₀ then D else 0) :=
              ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun z => if z = z₀ then D else 0)
          _ = D := tsum_ite_eq z₀ (fun _ => D)
    _ < ⊤ := by
        rw [lintegral_const, volume_pi, Measure.pi_univ]
        simpa using w012884.lt_top

private theorem w150181 {n d : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {U : w166840 X (n + 1)} {π : X' → X} (a : v506607 (n + 1)) (h : U.v372544 π d) : (U.slice a).v372544 π d :=
  ⟨fun x hx => h.1 x hx.1, fun x hx => h.2 x hx.1⟩

private theorem w987800 {n : ℕ} {X : Type} (U : w166840 X (n + 1)) (a : v506607 (n + 1)) (x : X) :
    ‖U.v489398 a x‖ ^ 2 ≤ (1 + ∑ i, ‖a i‖) ^ 2 * (1 + w142498 (U.p x)) := by
  have hN : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  set R := √(1 + w142498 (U.p x)) with w726349
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 (by linarith)
  have hp : ∀ j, ‖U.p x j‖ ≤ R := fun j => by
    rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
    have : ‖U.p x j‖ ^ 2 ≤ w142498 (U.p x) :=
      Finset.single_le_sum (f := fun i => ‖U.p x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    linarith
  have hT : ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖ ≤ (∑ i : Fin n, ‖a i.succ‖) * R := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)
  have ha0 : ‖a 0‖ ≤ ‖a 0‖ * R := le_mul_of_one_le_right (norm_nonneg _) hR1
  have w365541 : ‖U.v489398 a x‖ ≤ (1 + ∑ i, ‖a i‖) * R := by
    unfold w166840.v489398
    have h1 : ‖U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)‖ ≤
        ‖U.p x 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖) := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add le_rfl ?_)))
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    rw [Fin.sum_univ_succ]
    nlinarith [hp 0]
  have w043364 : R ^ 2 = 1 + w142498 (U.p x) := Real.sq_sqrt (by linarith)
  calc ‖U.v489398 a x‖ ^ 2 ≤ ((1 + ∑ i, ‖a i‖) * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) w365541 2
    _ = (1 + ∑ i, ‖a i‖) ^ 2 * (1 + w142498 (U.p x)) := by rw [mul_pow, w043364]

private theorem w358634 {φ : ℝ} {u w k : ℕ} (hk : 0 < k) (hu : u ≤ k * w) (hw : k * w < u + k) (hφ : 0 < φ) :
    φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) ≤ 1 + φ ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (u : ℝ) ≤ k * w := by exact_mod_cast hu
  have hw' : (k : ℝ) * w ≤ u + k := by exact_mod_cast hw.le
  have he : φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) = φ ^ ((2 * w : ℝ) - 2 * u / k) := by
    rw [← Real.rpow_natCast φ (2 * u), ← Real.rpow_mul hφ.le, ← Real.rpow_natCast φ (2 * w),
      ← Real.rpow_add hφ]
    congr 1
    push_cast
    ring
  have he0 : 0 ≤ (2 * w : ℝ) - 2 * u / k := by
    rw [sub_nonneg, div_le_iff₀ hk']
    nlinarith
  have w441559 : (2 * w : ℝ) - 2 * u / k ≤ 2 := by
    have : (2 * w : ℝ) - 2 ≤ 2 * u / k := by
      rw [le_div_iff₀ hk']
      nlinarith
    linarith
  rw [he]
  rcases le_total φ 1 with h1 | h1
  · have := Real.rpow_le_one hφ.le h1 he0
    nlinarith [sq_nonneg φ]
  · have := Real.rpow_le_rpow_of_exponent_le h1 w441559
    rw [Real.rpow_two] at this
    linarith

private theorem w925057 {φ A B C P M : ℝ} {u w k m : ℕ} (hk : 0 < k) (hu : u ≤ k * w)
    (hw : k * w < u + k) (hφ : 0 ≤ φ) (hB : 0 ≤ B) (hC : 0 < C) (hP : 0 < P)
    (hM : 1 + φ ^ 2 ≤ M * P) (h : φ ^ (2 * u) * B ≤ C * A) (E : ℝ≥0∞) :
    ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) ≤
      ENNReal.ofReal C ^ (k : ℝ)⁻¹ * ENNReal.ofReal M *
        (E * (ENNReal.ofReal B ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
  set c : ℝ := (k : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hA' : ENNReal.ofReal A ^ (-c) ≤
      ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) * ENNReal.ofReal C ^ c := by
    have h1 : ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ≤ ENNReal.ofReal A := by
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, div_le_iff₀ hC]
      linarith
    have h2 : ENNReal.ofReal A ^ (-c) ≤ ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ^ (-c) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hc0)
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hC]
    have w190810 : (ENNReal.ofReal C)⁻¹ ^ (-c) = ENNReal.ofReal C ^ c := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [w190810]
  have hφ' : ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) ≤ ENNReal.ofReal (M * P) := by
    rcases hφ.eq_or_lt with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · subst hw0
        have hu0 : u = 0 := by omega
        subst hu0
        simp only [mul_zero, pow_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · rw [zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
        exact zero_le
    · rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((w358634 hk hu hw h0).trans hM)
  have w432594 : ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) =
      ENNReal.ofReal M * ENNReal.ofReal ((P ^ m)⁻¹) := by
    have w646646 : 0 ≤ M := by
      have : 0 < M * P := by nlinarith [sq_nonneg φ]
      exact (pos_of_mul_pos_left this hP.le).le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul w646646]
    congr 1
    rw [pow_succ]
    field_simp
  calc ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹))
      ≤ ENNReal.ofReal (φ ^ (2 * w)) * E * ((ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) *
          ENNReal.ofReal C ^ c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) := by gcongr
    _ = (ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c)) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by ring
    _ ≤ ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by gcongr
    _ = ENNReal.ofReal C ^ c * ENNReal.ofReal M * (E * (ENNReal.ofReal B ^ (-c) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
          rw [w432594]; ring

private theorem w504736 {n w : ℕ} {X X' : Type} [TopologicalSpace X'] {U : w166840 X (n + 1)}
    {π : X' → X} (a : v506607 (n + 1)) {F : X' → ℂ} (hF : (U.pull π).w750543 F) :
    (U.pull π).w750543 (fun z => U.v489398 a (π z) ^ w * F z) := by
  intro O σ hσ
  have hF' := hF O σ hσ
  have hdiff : DifferentiableOn ℂ
      (fun ξ : v506607 (n + 1) => (ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) ^ w * (F ∘ σ) ξ) O :=
    DifferentiableOn.mul (Differentiable.differentiableOn (by fun_prop)) hF'
  refine hdiff.congr fun ξ hξ => ?_
  have hp : U.p (π (σ ξ)) = ξ := (hσ.2.2 ξ hξ).2
  simp [w166840.v489398, hp]

private theorem w850846 (l : v602443) (x : v938478) {n k r d m u w : ℕ} {X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] {U : w166840 X (n + 1)} {π : X' → X} {W : Fin r → X → ℂ}
    {g : Fin m → X → ℂ} {a : v506607 (n + 1)} {C : ℝ} (hU : U.w169128) (hπ : U.v372544 π d) (hk : 0 < k)
    (ha : (U.slice a).Δ ≠ 0) (hg : ∀ i, U.w750543 (g i)) (hu : u ≤ k * w) (hw : k * w < u + k)
    (hC : ∀ x ∈ U.Ω, ‖U.v489398 a x‖ ^ (2 * u) * v728589 g x ≤ C * v728589 W x) {G : X' → ℂ}
    (hG : G ∈ ((U.slice a).pull π).v124024 (((U.slice a).pull π).v434556 (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))) :
    ∃ F : X' → ℂ, (U.pull π).w750543 F ∧ (∀ z ∉ (U.pull π).Ω, F z = 0) ∧ (∀ z ∈ ((U.slice a).pull π).Ω, F z = G z) ∧
      (fun z => U.v489398 a (π z) ^ w * F z) ∈
        (U.pull π).v124024 ((U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1)) := by
  have hcov := l.cover (n + 1) X X' U π d hU hπ
  have hV : (U.pull π).w169128 := hcov.1
  have w738804 : ∀ i, (U.pull π).w750543 (g i ∘ π) := fun i => hcov.2.2.1 _ (hg i)
  obtain ⟨C0, w819175⟩ := x n
  obtain ⟨F, hF, hFG, -⟩ := w819175 X' (U.pull π) a (Fin m) (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1) hV ha w738804
    (by positivity) (by omega) G hG
  refine ⟨F, hF.1, hF.2.1, fun z hz => hFG hz, w504736 a hF.1, fun z hz => by simp [hF.2.1 z hz], ?_⟩
  set c : ℝ := (k : ℝ)⁻¹ with hc
  set C1 : ℝ := max C 1 with w821773
  set T : ℝ := ∑ i, ‖a i‖ with hT
  set K : ℝ≥0∞ := ENNReal.ofReal C1 ^ c * ENNReal.ofReal (1 + (1 + T) ^ 2) with hK
  have w387574 : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → X → ℂ) (x : X), 0 ≤ v728589 v x := fun v x =>
    Finset.sum_nonneg fun i _ => by positivity
  have w167635 : ∀ z, ‖U.v489398 a (π z) ^ w * F z‖ₑ ^ 2 * (U.pull π).v434556 (fun i => W i ∘ π) c (2 * (n + 1) + 1) z ≤
      K * (‖F z‖ₑ ^ 2 * (U.pull π).v434556 (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
    intro z
    by_cases hz : π z ∈ U.Ω
    · have hN : 0 ≤ w142498 (U.p (π z)) := Finset.sum_nonneg fun i _ => by positivity
      have hφ := w987800 U a (π z)
      have h1 : ‖U.v489398 a (π z)‖ ^ (2 * u) * v728589 g (π z) ≤ C1 * v728589 W (π z) :=
        (hC (π z) hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)   (hsq W _))
      have hM : 1 + ‖U.v489398 a (π z)‖ ^ 2 ≤ (1 + (1 + T) ^ 2) * (1 + w142498 (U.p (π z))) := by nlinarith
      have key := w925057 (m := 2 * n + 1 + 1) hk hu hw (norm_nonneg        _) (hsq g (π z))
        (lt_of_lt_of_le one_pos (le_max_right C 1)) (by linarith) hM h1     (‖F z‖ₑ ^ 2)
      have hE : ‖U.v489398 a (π z) ^ w * F z‖ₑ ^ 2 =
          ENNReal.ofReal (‖U.v489398 a (π z)‖ ^ (2 * w)) * ‖F z‖ₑ ^ 2 := by
        rw [enorm_mul, mul_pow, enorm_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm w 2]
      have hm : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
      simp only [w166840.v434556]
      rw [hE, hm]
      exact key
    · have : F z = 0 := hF.2.1 z hz
      simp [this]
  calc (U.pull π).v296260 (fun z => ‖U.v489398 a (π z) ^ w * F z‖ₑ ^ 2 *
        (U.pull π).v434556 (fun i => W i ∘ π) c (2 * (n + 1) + 1) z)
      ≤ (U.pull π).v296260 (fun z => K * (‖F z‖ₑ ^ 2 * (U.pull π).v434556 (fun i => g i ∘ π) c (2 * n + 1 + 1) z)) :=
        lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun z => w167635 z
    _ = K * (U.pull π).v296260 (fun z => ‖F z‖ₑ ^ 2 * (U.pull π).v434556 (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
        simp only [w166840.v296260, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' K _ w387574
    _ < ⊤ := ENNReal.mul_lt_top w387574.lt_top hF.2.2

private theorem w276603 {n : ℕ} {X : Type} [TopologicalSpace X] {V : w166840 X n} {f g : X → ℂ} (hf : V.w750543 f)
    (hg : V.w750543 g) : V.w750543 (fun x => f x + g x) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

private theorem w772980 {n : ℕ} {X : Type} [TopologicalSpace X] {V : w166840 X n} {f g : X → ℂ} (hf : V.w750543 f)
    (hg : V.w750543 g) : V.w750543 (fun x => f x * g x) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private theorem w244508 {n : ℕ} {X : Type} [TopologicalSpace X] {V : w166840 X n} (b : ℂ) : V.w750543 (fun _ => b) :=
  fun _ _ _ => differentiableOn_const b

private theorem w854739 {n : ℕ} {X ι : Type} [TopologicalSpace X] {V : w166840 X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i, V.w750543 (f i)) : V.w750543 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w244508 (V := V) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using w276603 (hf i) ih

private theorem w947094 {n : ℕ} {X : Type} [TopologicalSpace X] {V : w166840 X n} {f : X → ℂ} (hf : V.w750543 f)
    (e : ℕ) : V.w750543 (fun x => f x ^ e) := by
  induction e with
  | zero => simpa using w244508 (V := V) 1
  | succ e ih => simpa [pow_succ] using w772980 ih hf

private theorem w601641 {n : ℕ} {X : Type} [TopologicalSpace X] (V : w166840 X (n + 1)) (a : v506607 (n + 1)) :
    V.w750543 (V.v489398 a) := by
  intro O σ h
  have hd : DifferentiableOn ℂ (fun ξ : v506607 (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) O := by
    fun_prop
  refine hd.congr fun ξ hξ => ?_
  simp [w166840.v489398, (h.2.2 ξ hξ).2]

private theorem w153841 (c : w624524) {n : ℕ} {X : Type} [TopologicalSpace X]
    {V : w166840 X (n + 1)} {a : v506607 (n + 1)} (hV : V.w169128) (e : ℕ) :
    ∀ f : X → ℂ, V.w750543 f → (∀ x ∈ V.Ω, V.v489398 a x ^ e * f x = 0) → ∀ x ∈ V.Ω, f x = 0 := by
  induction e with
  | zero => intro f _ h x hx; simpa using h x hx
  | succ e ih =>
    intro f hf h
    have h' := ih (fun x => V.v489398 a x * f x) (w772980 (w601641 V a) hf)
      (fun x hx => by rw [← mul_assoc, ← pow_succ]; exact h x hx)
    exact (c.w112022 n X V a f hV hf).1 h'

private theorem w130018 (c : w624524) {n N : ℕ} {X : Type} [TopologicalSpace X]
    {V : w166840 X (n + 1)} {a : v506607 (n + 1)} (hV : V.w169128) {w : Fin N → ℕ} (hw : Function.Injective w)
    {s : Fin N → ℕ} {F : ∀ i, Fin (s i) → X → ℂ} (hF : ∀ i j, V.w750543 (F i j))
    (hind : ∀ i, LinearIndependent ℂ (fun j => (V.slice a).Ω.indicator (F i j))) :
    LinearIndependent ℂ (fun p : Σ i, Fin (s i) => fun z => V.v489398 a z ^ w p.1 * F p.1 p.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c' hc
  by_contra w713276
  obtain ⟨p, hp⟩ := not_forall.1 w713276
  set I : Finset (Fin N) := Finset.univ.filter (fun i => ∃ j, c' ⟨i, j⟩ ≠ 0)
  have w214098 : I.Nonempty := ⟨p.1, by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p.2, hp⟩⟩
  obtain ⟨i₀, w521638, w159613⟩ := I.exists_min_image w w214098
  set h : Fin N → X → ℂ := fun i z => ∑ j, c' ⟨i, j⟩ * F i j z
  have hrel : ∀ z, ∑ i, V.v489398 a z ^ w i * h i z = 0 := by
    intro z
    have := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_sigma] at this
    simpa [h, Finset.mul_sum, mul_left_comm] using this
  have w579418 : ∀ i ∉ I, ∀ z, h i z = 0 := by
    intro i hi z
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    simp [h, hi]
  set H : X → ℂ := fun z => ∑ i, V.v489398 a z ^ (w i - w i₀) * h i z
  have w022106 : ∀ z, V.v489398 a z ^ w i₀ * H z = 0 := by
    intro z
    rw [← hrel z]
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (w159613 i hi)]
    · simp [w579418 i hi z]
  have w903666 : V.w750543 H := w854739 _ fun i =>
    w772980 (w947094 (w601641 V a) _) (w854739 _ fun j => w772980 (w244508 _) (hF i j))
  have w152520 : ∀ z ∈ V.Ω, H z = 0 := w153841 c hV (w i₀) H w903666 (fun z _ => w022106 z)
  have w099264 : ∀ z ∈ (V.slice a).Ω, h i₀ z = 0 := by
    intro z hz
    have hf : V.v489398 a z = 0 := by
      simp only [w166840.slice] at hz
      simp [w166840.v489398, hz.2]
    have w333658 := w152520 z hz.1
    simp only [H] at w333658
    rw [Finset.sum_eq_single i₀] at w333658
    · simpa using w333658
    · intro i _ hi
      by_cases w894497 : i ∈ I
      · have hpos : 0 < w i - w i₀ :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne (w159613 i w894497) (fun e => hi (hw e.symm)))
        simp [hf, zero_pow hpos.ne']
      · simp [w579418 i w894497 z]
    · simp
  have hc0 := (Fintype.linearIndependent_iff.1 (hind i₀)) (fun j => c' ⟨i₀, j⟩) (by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hz : z ∈ (V.slice a).Ω
    · simp only [Set.indicator_of_mem hz]
      exact w099264 z hz
    · simp [Set.indicator_of_notMem hz])
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at w521638
  obtain ⟨j, hj⟩ := w521638
  exact hj (hc0 j)

private theorem w772202 (l : v602443) (c : w624524) (x : v938478) {n : ℕ} (ih : w205487 n) :
    w205487 (n + 1) := by
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have : (ae (volume : Measure (v506607 (n + 1)))).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨a, ha⟩ : ∃ a : v506607 (n + 1), (U.slice a).Δ ≠ 0 := (l.slice n X U hU).1.exists
  have hS := (l.slice n X U hU).2 a ha
  obtain ⟨N, w, u, m, g, C, w733756, hwu, hg, w820695, hC, hr⟩ := w438592.w560578.w558219.w213648 c hU ha hk hW hind
  have hG := fun i => ih k (m i) d X X' (U.slice a) π (g i) hS.1 (w150181 a hπ) hk
    (fun j => hS.2.2.1 _ (hg i j)) (w820695 i)
  choose s G hsG w630313 w114812 using hG
  have hF := fun i j => w850846 l x hU hπ hk ha (hg i) (hwu i).1 (hwu i).2 (hC i) (w114812 i j)
  choose F w134715 hF0 w839783 w535991 using hF
  have hV := (l.cover (n + 1) X X' U π d hU hπ).1
  refine ⟨∑ i, s i, fun j => (fun p : Σ i, Fin (s i) => fun z => U.v489398 a (π z) ^ w p.1 * F p.1 p.2 z)
    (finSigmaFinEquiv.symm j), ?_, ?_, fun j => w535991 _ _⟩
  · calc d * r ≤ d * (k * ∑ i, m i) := Nat.mul_le_mul_left _ hr
      _ = k * ∑ i, d * m i := by rw [← Finset.mul_sum]; ring
      _ ≤ k * ∑ i, k ^ n * s i := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => hsG i)
      _ = k ^ (n + 1) * ∑ i, s i := by rw [← Finset.mul_sum]; ring
  · have w099264 : ∀ i, LinearIndependent ℂ (fun j => ((U.pull π).slice a).Ω.indicator (F i j)) := by
      intro i
      convert w630313 i using 1
      funext j z
      by_cases hz : z ∈ ((U.slice a).pull π).Ω
      · exact (Set.indicator_of_mem hz _).trans (w839783 i j z hz)
      · exact (Set.indicator_of_notMem hz _).trans ((w114812 i j).2.1 z hz).symm
    exact (w130018 c (V := U.pull π) (a := a) hV w733756 w134715 w099264).comp _
      finSigmaFinEquiv.symm.injective

theorem w039304 : w775438 := by
  intro l c x n
  induction n with
  | zero => exact w835805
  | succ n ih => exact w772202 l c x ih

end w439130.w705092.v262492
