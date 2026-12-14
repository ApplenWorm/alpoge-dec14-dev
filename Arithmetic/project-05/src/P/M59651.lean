module
public import P.M19170
public import P.M72888
public import P.M11688
public import P.M56592

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial

namespace w493976
variable {k : Type} [Field k] {r : ℕ} {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

theorem w183499 (ω : w473788 ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.w524619 o ξ σ)
    (w938824 : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [w938824]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [w938824, div_one]
  have w424023 : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, w424023, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end w493976

open w493976 in
theorem w188386 : w493976 := by
  intro w361493 w093516 hInt w289481 k _ _ r ι _ ρ hρ ω G w217862 w005232 K _ _ o ξ hg ι' _ σ e hσ w875786 hno ε hε
  classical
  obtain ⟨Φ⟩ := w361493 k r ι ρ hρ ω G w217862 w005232 K o ξ hg
  obtain ⟨N, hPs⟩ := w093516 k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let w195382 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ w195382, ω.v721114 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ w217862 b hb1 hb2 ι' σ (w083411 ω hρ hg.1 Φ w875786 hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (w473788.v721114.v078602 w195382 hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose w688233 hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := w183499 ω hno hg.1.2.1
  choose w333723 w544874 w457948 w308868 w716775 w513159 using fun g : K => w876982 (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ w195382, X b) * σ i₀ * ∏ g ∈ 𝒢, w333723 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ w195382, 1 + e + ∑ g ∈ 𝒢, w457948 g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => w308868 g)
  have w401847 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => w716775 g)
  obtain ⟨w751243, w708367, hc⟩ := w289481 k r ι Unit ρ hρ ω G w217862 w005232 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |w751243|, fun d => |w688233 d| + e * |w708367 d|, hqhom, w401847, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.w522358 z
  have hD := w473788.w466381 F
  have hh := logHeight_nonneg z
  have w207662 := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w765496 : A₀ * ω.w166049 z ≤ |A₀| * ω.w166049 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : w688233 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |w688233 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have w985211 : 0 ≤ (e : ℝ) * |w751243| * ω.w166049 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have w807650 : 0 ≤ (e : ℝ) * |w708367 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have w890871 : 0 ≤ |A₀| * ω.w166049 z := mul_nonneg (abs_nonneg _) hbc
  have w595136 : 0 ≤ (N : ℝ) * ω.w166049 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have w819175 : 0 ≤ |w688233 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have w301124 : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.w662836 fun _ : Unit => q := (w473788.v294081.v753664.w660725 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : w751243 * ω.w166049 z ≤ |w751243| * ω.w166049 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : w708367 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |w708367 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|w751243| * ω.w166049 z + |w708367 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have w884877 : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (w473788.v294081.v753664.v754373 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self w884877
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact w205920 ω hρ hg z hzρ w884877
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, w465852 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w884877)) hqz
    obtain ⟨w880167, w004919, w840784⟩ := w298033 ξ x hspec q hxq
    have w641775 : ∀ l, ξ l ∈ w880167.A ∧ w880167.val (ξ l) = x l := fun l => by simpa using w840784 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ w880167.A ∧ w880167.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using w840784 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ w880167.A := fun p => (w840784 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ w880167.A := fun a ha => w943074 w880167 ξ hA w004919 ha w401847
    have w003287 : ∀ b ∈ w195382, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ w880167.A ∧
        w880167.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have w529691 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ w880167.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have w660710 : w880167.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [v122144 w880167 (w641775 b).1 hinv w529691, (w641775 b).2]
      have hy : ∀ l, ξ l / ξ b ∈ w880167.A ∧ w880167.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact w880167.A.mul_mem (w641775 l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, v939105 w880167 (w641775 l).1 hinv, (w641775 l).2, w660710, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := w921950 w880167 hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have w051176 : ∀ g ∈ 𝒢, g ∈ w880167.A := fun g hg' => by
      have hinv := hdvd (w333723 g) ((Finset.dvd_prod_of_mem w333723 hg').mul_left _)
      have : g = aeval ξ (w544874 g) * (aeval ξ (w333723 g))⁻¹ := by rw [← w513159 g, mul_inv_cancel_right₀ (w716775 g)]
      rw [this]
      exact w880167.A.mul_mem (hA _) hinv
    have w455812 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := w455671 ω σ hσ x hxo i₀ w455812
    have w536415 : ∀ w ∈ S, c w ∈ w195382 := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have w789912 : ∀ b ∈ w195382, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (w880167.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨w945463, w351557⟩ := Finset.mem_filter.1 hw
      have := (w003287 b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← w351557]
      exact (hS w w945463).2.2.1 l
    have w194354 : ∀ l, w880167.val (ξ l) = x l := fun l => (w641775 l).2
    have w585670 : ∀ i, w880167.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (w840784 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (w880167.val (ξ l))) ^ e / ⨆ i, v (w880167.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (w880167.val (ξ l))) ^ e / ⨆ i, w (w880167.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [w194354, w585670, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let w953869 : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (w880167.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ w195382, w953869 b := by
      rw [← Finset.sum_fiberwise_of_maps_to w536415]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have w351557 := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (w003287 b hb p).2
      rw [w351557]
      simp only [hcb]
    have w137697 := hC (finrank ℚ F) F rfl w880167 w051176 (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨w953869, fun b hb => ⟨_, w789912 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have w578311 : (fun l => w880167.val (ξ l)) = x := funext w194354
    rw [w578311] at w137697
    have w162088 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.w166049 x := by
      have h := w782690.w198793 ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero w884877)
    have w208284 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, w465852 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero w884877))
    have w466022 : ω.w166049 x = ω.w166049 z := by
      rw [hxs]
      exact w288797 ω z (inv_ne_zero w884877)
    rw [hhx, w466022] at w137697
    rw [hhx, w208284] at hsplit
    rw [w466022] at w162088
    have w285842 : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.w166049 z :=
      mul_le_mul_of_nonneg_left w162088 (Nat.cast_nonneg _)
    nlinarith

end w387988.w430892
