module
public import P.M28044
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

noncomputable section

namespace w387988.w875162

open Filter Topology

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

private lemma w891195 {f φ : ℂ → ℂ} (hf : Differentiable ℂ f) (hφ : Differentiable ℂ φ)
    (h : ∀ z, φ z = 0 → f z = 0 ∧ deriv φ z ≠ 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, f z = φ z * q z := by
  classical
  refine ⟨fun z => if φ z = 0 then deriv f z / deriv φ z else f z / φ z, fun z₀ => ?_, fun z => ?_⟩
  · by_cases h₀ : φ z₀ = 0
    · obtain ⟨hf₀, hd⟩ := h z₀ h₀
      have hs : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → Differentiable ℂ (dslope F z₀) := fun hF z =>
        ((Complex.differentiableOn_dslope (s := Set.univ) univ_mem).2 hF.differentiableOn z
          trivial).differentiableAt univ_mem
      have w713276 : ∀ᶠ z in 𝓝 z₀, dslope φ z₀ z ≠ 0 :=
        (hs hφ).continuous.continuousAt.eventually_ne (by rwa [dslope_same])
      refine ((hs hf z₀).div (hs hφ z₀) (by rwa [dslope_same])).congr_of_eventuallyEq ?_
      filter_upwards [w713276] with z hz
      by_cases hz₀ : z = z₀
      · rw [hz₀]
        simp [h₀, dslope_same]
      · have e₁ := sub_smul_dslope f z₀ z
        have e₂ := sub_smul_dslope φ z₀ z
        rw [hf₀, sub_zero, smul_eq_mul] at e₁
        rw [h₀, sub_zero, smul_eq_mul] at e₂
        have hs₀ : z - z₀ ≠ 0 := sub_ne_zero.2 hz₀
        have w836293 : φ z ≠ 0 := by rw [← e₂]; exact mul_ne_zero hs₀ hz
        simp only [w836293, ↓reduceIte]
        rw [← e₁, ← e₂, mul_div_mul_left _ _ hs₀]
        rfl
    · have w713276 : ∀ᶠ z in 𝓝 z₀, φ z ≠ 0 := hφ.continuous.continuousAt.eventually_ne h₀
      refine ((hf z₀).div (hφ z₀) h₀).congr_of_eventuallyEq ?_
      filter_upwards [w713276] with z hz
      simp [hz]
  · by_cases h₀ : φ z = 0
    · simp [h₀, (h z h₀).1]
    · simp only [h₀, ↓reduceIte]
      field_simp

private lemma w355572 {φ : ℂ → ℂ} {A B : ℂ → ℝ} (hφ : Differentiable ℂ φ)
    (hd : ∀ z, φ z = 0 → deriv φ z ≠ 0) (hA : Continuous A) (hB : Continuous B)
    (h : ∀ z, φ z ≠ 0 → A z = B z) (z₀ : ℂ) : A z₀ = B z₀ := by
  by_cases h₀ : φ z₀ = 0
  · have w000881 : ∀ᶠ z in 𝓝[≠] z₀, φ z ≠ 0 := by
      rcases (hφ.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with h' | h'
      · exact absurd (by simpa using Filter.EventuallyEq.deriv_eq h') (hd z₀ h₀)
      · exact h'
    have h₁ : Tendsto (fun z => A z - B z) (𝓝[≠] z₀) (𝓝 (A z₀ - B z₀)) :=
      ((hA.sub hB).tendsto z₀).mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun z => A z - B z) (𝓝[≠] z₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (w000881.mono fun z hz => by simp [h z hz])
    exact sub_eq_zero.1 (tendsto_nhds_unique h₁ h₂)
  · exact h z₀ h₀

private lemma w898714 {g φ q : ℂ → ℂ} {x : ℂ} {e n : ℕ} (hφ : Differentiable ℂ φ)
    (hq : Differentiable ℂ q) (hg : ∀ z, g z = φ z * q z) (he : analyticOrderAt φ x = e)
    (h : ∀ k < n + e, iteratedDeriv k g x = 0) : ∀ k < n, iteratedDeriv k q x = 0 := by
  obtain rfl : g = φ * q := funext hg
  have h₁ := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((hφ.analyticAt x).mul (hq.analyticAt x))).2 h
  rw [analyticOrderAt_mul (hφ.analyticAt x) (hq.analyticAt x), he] at h₁
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hq.analyticAt x)).1 ?_
  generalize analyticOrderAt q x = a at h₁ ⊢
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
    norm_cast at h₁ ⊢
    omega

private def w036484 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (m : ℕ) (S : ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ ω ∈ Λ.lattice, ∀ z, ‖u (z + ω)‖ = ‖Complex.exp (η ω * (m * z + m * ω / 2 + S))‖ * ‖u z‖

private lemma w765090 (hθ : v907411 Λ η θ) {ω : ℂ} (hω : ω ∈ Λ.lattice) (a z : ℂ) :
    ‖θ (z + ω - a)‖ = ‖Complex.exp (η ω * (1 * z + 1 * ω / 2 + -a))‖ * ‖θ (z - a)‖ := by
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have hs₁ : ‖((s : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [show z + ω - a = z - a + ω by ring, hs (z - a), norm_mul, norm_mul, hs₁, one_mul,
    show η ω * (z - a + ω / 2) = η ω * (1 * z + 1 * ω / 2 + -a) by ring]

private lemma w306917 (hθ : v907411 Λ η θ) {m : ℕ} {S a : ℂ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (ht : w036484 Λ η (m + 1) S g) (ha : g a = 0) :
    ∃ q, Differentiable ℂ q ∧ w036484 Λ η m (S + a) q ∧ ∀ z, g z = θ (z - a) * q z := by
  have hφ : Differentiable ℂ fun z => θ (z - a) := hθ.differentiable.comp (differentiable_id.sub_const a)
  have hd : ∀ z, θ (z - a) = 0 → deriv (fun z => θ (z - a)) z ≠ 0 := fun z hz => by
    rw [deriv_comp_sub_const]
    exact hθ.simple _ ((hθ.zero_iff _).1 hz)
  obtain ⟨q, hq, hgq⟩ := w891195 hg hφ fun z hz => by
    refine ⟨?_, hd z hz⟩
    have h₁ := ht _ ((hθ.zero_iff _).1 hz) a
    rw [ha, norm_zero, mul_zero, show a + (z - a) = z by ring] at h₁
    exact norm_eq_zero.1 h₁
  have hqc := hq.continuous
  refine ⟨q, hq, fun ω hω => w355572 hφ hd (A := fun z => ‖q (z + ω)‖)
    (B := fun z => ‖Complex.exp (η ω * (m * z + m * ω / 2 + (S + a)))‖ * ‖q z‖) (by fun_prop) (by fun_prop)
    (fun z hz => ?_), hgq⟩
  have h₁ := ht ω hω z
  rw [hgq, hgq, norm_mul, norm_mul, w765090 hθ hω] at h₁
  have key : Complex.exp (η ω * (((m + 1 : ℕ) : ℂ) * z + ((m + 1 : ℕ) : ℂ) * ω / 2 + S)) =
      Complex.exp (η ω * (1 * z + 1 * ω / 2 + -a)) * Complex.exp (η ω * (m * z + m * ω / 2 + (S + a))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [key, norm_mul] at h₁
  have hpos : ‖Complex.exp (η ω * (1 * z + 1 * ω / 2 + -a))‖ * ‖θ (z - a)‖ ≠ 0 :=
    mul_ne_zero (by simp [Complex.exp_ne_zero]) (norm_ne_zero_iff.2 hz)
  apply mul_left_cancel₀ hpos
  linear_combination h₁

private lemma w316202 {S a : ℂ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (ht : w036484 Λ η 0 S g) (ha : g a = 0) : g = 0 := by
  set c : ℂ := -((η 1 * S).re - (η Complex.I * S).re * Complex.I) with hc
  have hη : ∀ ω : ℂ, η ω = ω.re * η 1 + ω.im * η Complex.I := fun ω => by
    have e : ω = ω.re • (1 : ℂ) + ω.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]
      exact (Complex.re_add_im ω).symm
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have w795422 : ∀ ω : ℂ, (c * ω).re + (η ω * S).re = 0 := fun ω => by
    rw [hη ω, hc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  set h : ℂ → ℂ := fun z => Complex.exp (c * z) * g z with hh
  have hdiff : Differentiable ℂ h := by fun_prop
  have hper : ∀ ω ∈ Λ.lattice, ∀ z, ‖h (z + ω)‖ = ‖h z‖ := fun ω hω z => by
    have e : (c * (z + ω)).re + (η ω * ((0 : ℕ) * z + (0 : ℕ) * ω / 2 + S)).re = (c * z).re := by
      have := w795422 ω
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, mul_add, Complex.add_re] at this ⊢
      linarith
    simp only [hh, norm_mul, ht ω hω z, Complex.norm_exp]
    rw [← mul_assoc, ← Real.exp_add, e]
  set K : Set ℂ := (fun p : ℝ × ℝ => p.1 • Λ.ω₁ + p.2 • Λ.ω₂) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdiff.continuous.continuousOn
  have hbound : ∀ z, ‖h z‖ ≤ C := fun z => by
    have hz : z = (Λ.basis.repr z 0) • Λ.ω₁ + (Λ.basis.repr z 1) • Λ.ω₂ := by
      simpa [Fin.sum_univ_two] using (Λ.basis.sum_repr z).symm
    set r := Λ.basis.repr z 0
    set t := Λ.basis.repr z 1
    have hω : (⌊r⌋ : ℂ) * Λ.ω₁ + (⌊t⌋ : ℂ) * Λ.ω₂ ∈ Λ.lattice := PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
    have hw : Int.fract r • Λ.ω₁ + Int.fract t • Λ.ω₂ ∈ K :=
      ⟨(Int.fract r, Int.fract t), ⟨⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩, rfl⟩
    have hsum : z = (Int.fract r • Λ.ω₁ + Int.fract t • Λ.ω₂) + ((⌊r⌋ : ℂ) * Λ.ω₁ + (⌊t⌋ : ℂ) * Λ.ω₂) := by
      conv_lhs => rw [hz]
      simp only [Complex.real_smul, Int.fract]
      push_cast
      ring
    rw [hsum, hper _ hω]
    exact hC _ hw
  have hb : Bornology.IsBounded (Set.range h) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; exact hbound z⟩
  funext z
  have h₁ : h z = h a := hdiff.apply_eq_apply_of_bounded hb z a
  simp only [hh, ha, mul_zero] at h₁
  simpa [Complex.exp_ne_zero] using h₁

private lemma w812241 (hθ : v907411 Λ η θ) {Γ : Type} [Fintype Γ] (x : Γ → ℂ)
    (hx : ∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') (m : ℕ) :
    ∀ (S : ℂ) (g : ℂ → ℂ) (n : Γ → ℕ), Differentiable ℂ g → w036484 Λ η m S g →
      (∀ γ, ∀ k < n γ, iteratedDeriv k g (x γ) = 0) → m < ∑ γ, n γ → g = 0 := by
  classical
  induction m with
  | zero =>
    intro S g n hg ht hz hn
    obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn.ne'
    exact w316202 hg ht (by simpa using hz γ 0 (Nat.pos_of_ne_zero hγ))
  | succ m ih =>
    intro S g n hg ht hz hn
    obtain ⟨γ₀, -, w730233⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ γ, n γ ≠ 0)
    obtain ⟨q, hq, w710418, hgq⟩ :=
      w306917 hθ hg ht (by simpa using hz γ₀ 0 (Nat.pos_of_ne_zero w730233))
    have hφ : Differentiable ℂ fun z => θ (z - x γ₀) :=
      hθ.differentiable.comp (differentiable_id.sub_const _)
    have hq₀ := ih (S + x γ₀) q (Function.update n γ₀ (n γ₀ - 1)) hq w710418 ?_ ?_
    · funext z
      rw [hgq z, hq₀]
      simp
    · intro γ k hk
      by_cases hγ : γ = γ₀
      · subst hγ
        rw [Function.update_self] at hk
        refine w898714 (e := 1) hφ hq hgq ?_ (fun k hk => hz _ k (by omega)) k hk
        refine ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hφ.analyticAt _)).2
          ⟨fun k hk => ?_, ?_⟩)
        · obtain rfl : k = 0 := by omega
          simpa using (hθ.zero_iff 0).2 (zero_mem _)
        · rw [iteratedDeriv_one, deriv_comp_sub_const, sub_self]
          exact hθ.simple 0 (zero_mem _)
      · rw [Function.update_of_ne hγ] at hk
        refine w898714 (e := 0) hφ hq hgq ?_ (fun k hk => hz _ k (by omega)) k hk
        rw [Nat.cast_zero, (hφ.analyticAt _).analyticOrderAt_eq_zero]
        exact fun h₀ => hγ (hx _ _ ((hθ.zero_iff _).1 h₀))
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)] at hn
      omega

theorem w392878 : w142919 := by
  intro Λ η θ hθ N T u Γ _ x hu hx hz
  rcases le_or_gt (Fintype.card Γ * T) (2 * N) with h | h
  · exact Or.inr h
  refine Or.inl (w812241 hθ x hx (2 * N) 0 u (fun _ => T) hu.1 (fun ω hω z => ?_) hz ?_)
  · rw [hu.2 ω hω z, norm_mul,
      show (N : ℂ) * η ω * (2 * z + ω) = η ω * (((2 * N : ℕ) : ℂ) * z + ((2 * N : ℕ) : ℂ) * ω / 2 + 0) by
        push_cast; ring]
  · simpa [Finset.sum_const, Finset.card_univ] using h

end w387988.w875162
