module
public import P.M59651
public import P.M97548

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

namespace w743285

theorem w560223 {F : Type} [Field F] [NumberField F] {r : ℕ} (z : Fin (r + 1) → F) (t : F) (e : ℕ) :
    0 ≤ w166684 z t e :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

end w743285

open w493976 w743285 in
theorem w928801 : w743285 := by
  intro w361493 w093516 hMul w289481 k _ _ r ι _ ρ hρ ω G w217862 w005232 K _ _ o ξ hg s e hs w418967 hno ε hε
  classical
  obtain ⟨Φ⟩ := w361493 k r ι ρ hρ ω G w217862 w005232 K o ξ hg
  obtain ⟨N, hPs⟩ := w093516 k r ι ρ hρ ω K o ξ Φ Unit (fun _ => s) e (fun _ => hs) hno
  obtain ⟨-, hs0⟩ := w183499 ω hno hg.1.2.1
  let w195382 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ w195382, ω.v721114 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    have w718680 : aeval (fun l => ξ l / ξ b) s ≠ 0 := by
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, w465852 hs]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb2)) hs0
    exact hMul k r ι ρ hρ ω K o ξ Φ w217862 b hb1 hb2 s w718680 (w418967 b hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (w473788.v721114.v078602 w195382 hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose w688233 hC using h𝒢
  choose w333723 w544874 w457948 w308868 w716775 w513159 using fun g : K => w876982 (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ w195382, X b) * s * ∏ g ∈ 𝒢, w333723 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ w195382, 1 + e + ∑ g ∈ 𝒢, w457948 g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul hs).mul
      (IsHomogeneous.prod _ _ _ fun g _ => w308868 g)
  have w401847 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hs0)
      (Finset.prod_ne_zero_iff.2 fun g _ => w716775 g)
  obtain ⟨w751243, w708367, hc⟩ := w289481 k r ι Unit ρ hρ ω G w217862 w005232 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |w751243|, fun d => |w688233 d| + e * |w708367 d|, hqhom, w401847, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.w522358 z
  have hD := w473788.w466381 F
  have hh := logHeight_nonneg z
  have w100591 := w560223 z (aeval z s) e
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
    have w240261 : aeval z s ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, h0, mul_zero, zero_mul])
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
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right s).mul_right _)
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
    have w240830 : aeval x s ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := w455671 ω (fun _ : Unit => s) (fun _ => hs) x hxo () w240830
    simp only [ciSup_const] at hS hsplit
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
    have hlt : ∀ w ∈ S, w (aeval z s) < w (z (c w)) ^ e := by
      intro w hw
      obtain ⟨-, h2, -, h4⟩ := hS w hw
      have hzb : z (c w) ≠ 0 := fun h0 => h2 (by rw [hx]; simp [h0])
      have heq : (fun l => x l / x (c w)) = (z (c w))⁻¹ • z := by
        rw [hx]
        funext l
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [heq, w465852 hs, map_mul, map_pow, map_inv₀, inv_pow,
        inv_mul_lt_iff₀ (pow_pos ((FinitePlace.pos_iff).2 hzb) e), mul_one] at h4
      exact h4
    have w194354 : ∀ l, w880167.val (ξ l) = x l := fun l => (w641775 l).2
    have w483853 : w880167.val (aeval ξ s) = aeval x s := (w840784 s).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / v (aeval x s)) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / w (aeval x s)) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (w880167.val (ξ l))) ^ e /
          ⨆ i : Unit, v (w880167.val (aeval ξ ((fun _ => s) i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (w880167.val (ξ l))) ^ e / ⨆ i : Unit, w (w880167.val (aeval ξ ((fun _ => s) i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [w194354, w483853, ciSup_const, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let w953869 : Fin (r + 1) → ℝ := fun b => ∑ w ∈ S.filter (fun w => c w = b),
      (-Real.log (w (w880167.val (aeval (fun l => ξ l / ξ b) s))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    have ht₂ : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ b ∈ w195382, w953869 b := by
      rw [← Finset.sum_fiberwise_of_maps_to w536415]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have w351557 := (Finset.mem_filter.1 hw).2
      rw [w351557, (w003287 b hb s).2]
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
    have w055033 := w746323 z w240261 e S c hlt
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero w884877)
    have w466022 : ω.w166049 x = ω.w166049 z := by
      rw [hxs]
      exact w288797 ω z (inv_ne_zero w884877)
    rw [logHeight_eq_zero_of_subsingleton (fun _ : Unit => aeval x s), hhx] at hsplit
    rw [hhx, w466022] at w137697
    rw [w466022] at w162088
    have w285842 : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.w166049 z :=
      mul_le_mul_of_nonneg_left w162088 (Nat.cast_nonneg _)
    have w361782 : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ w ∈ S, -Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Finset.sum_sub_distrib _ _
    nlinarith

end w387988.w430892
