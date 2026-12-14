module

public import P.M82919
public import P.M24581
public import P.M56586
public import P.M98702
public import P.M38486
public import P.M21374
public import P.M56011
public import P.M88355
public import P.M90468
public import P.M88876

@[expose] public section

namespace w920300.v335278

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace w334899

theorem w382986 (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        w008144 (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * w806548 σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * w150584 (w883580.w761053 M) σ s pj with w517647
  have hF : HasSum F (∑ σ, φ σ * w806548 σ s) :=
    hasSum_sum fun σ _ => (w527790 σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with w768611
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [w768611, Prod.mk.injEq] at h
    exact Prod.ext (w138413 h.1) (by simpa using h.2)
  have w579418 : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, w573381⟩ := w191246 hp
      exact hx ⟨(v, j - 1), Prod.ext w573381 (by simp only [w768611]; omega)⟩
    simp only [w517647, w150584, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff w579418).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := w800343 v
  simp only [Function.comp, w517647, w768611, w150584, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, w883580.w761053]
  · rw [if_pos hd, ← w070535 φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem w082812 (hR : w590000) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          w008144 (K := ℚ) (w780900 H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (w792657 H ψ)
  have hrc : w838591 (w792657 H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with w332491
  have hB : B.Finite := w733506 M
  set T := (w669268 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => w411799 w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := w746702 T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with w636585
  refine ⟨E₀, w787103 _ _ _ hN, fun s hs => w456394 _ _ _ hN ha hs,
    w650251 _ _ _ hN ha, w607272 _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := w632003 T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [w074921 H ψ]
  convert w462883 (fun g => (w792657 H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun w685206 : T × ℕ => ((w685206.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), w685206.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', w845956 _ c hrc w (j + 1) (by omega)]

end w334899

open w334899 in
theorem w701598 (hR : w590000) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, w780900 H ψ σ * w806548 σ s =
        -deriv (w258296 (w780900 H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, w076856, w148147, w076789, w845739⟩ := w082812 hR H ψ
  refine ⟨E, hE, w076856, w148147, w076789, fun s hs => ?_⟩
  have hsum := (w382986 (w780900 H ψ) hs).add (w845739 s hs)
  have w491845 : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      w008144 (K := ℚ) (w780900 H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, w780900 H ψ σ * w806548 σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(w795897 (w780900 H ψ) hs).deriv, w491845.tsum_eq]
  ring

theorem w889552 (σ τ : Gal(M/ℚ)) (s : ℂ) :
    w806548 (τ * σ * τ⁻¹) s = w806548 σ s := by
  unfold w806548
  congr 1
  funext pj
  unfold w150584
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have w462571 : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [w462571, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← w334899.w139192 (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end w920300.v335278
