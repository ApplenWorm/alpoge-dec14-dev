module

public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428

open MvPolynomial

namespace w584956

theorem w606511 (σ : w260135 ≃ₐ[ℚ] w260135) (f : w260135) (z : ℚ × ℚ) : ev (σ f) z = ev f (w284285 σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : w260135 →ₐ[ℚ] w260135) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : w260135 →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, w284285] using this

theorem w741513 (σ τ : w260135 ≃ₐ[ℚ] w260135) (z : ℚ × ℚ) :
    w284285 (σ.trans τ) z = w284285 σ (w284285 τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (w284285 τ z), ev (σ (X 1)) (w284285 τ z))
  rw [w606511 τ (σ (X 0)) z, w606511 τ (σ (X 1)) z]

theorem w507203 (σ : w260135 ≃ₐ[ℚ] w260135) (z : ℚ × ℚ) : w284285 σ.symm (w284285 σ z) = z := by
  change (ev (σ.symm (X 0)) (w284285 σ z), ev (σ.symm (X 1)) (w284285 σ z)) = z
  rw [← w606511, ← w606511]
  simp [ev]

theorem w373755 (σ : w260135 ≃ₐ[ℚ] w260135) (z : ℚ × ℚ) : w284285 σ (w284285 σ.symm z) = z := by
  simpa using w507203 σ.symm z

theorem v629719 (σ : w260135 ≃ₐ[ℚ] w260135) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem w010155 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [w284285, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [w284285, ev, hz, eval_zero] using this

theorem w125153 (p : w260135) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set w011396 : Fin 2 → ℤ := ![z.1, z.2]
  have w525928 : ∀ i, M * D ∣ w011396 i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, w011396 i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have w512847 : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((w525928 i).trans ((dvd_pow_self (w011396 i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => w011396 j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (w512847 m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (w011396 i : ℚ) := by
      funext i
      fin_cases i <;> simp [w011396]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (w512847 m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem v922057 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      w284285 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := w125153 (σ (X 0)) (w010155 σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := w125153 (σ (X 1)) (w010155 σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, w986238⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, w779527⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext w986238 w779527⟩

theorem w170903 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (f : w260135) (S : Set (ℚ × ℚ))
    (h : w098372 f S) : w098372 (σ f) (w284285 σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := v922057 σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, w503105, hw⟩ := hL z h1 h2
  have w945463 : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w w945463 hw1 w503105
    _ = val (σ f) z := by rw [val, val, w606511, hw]

theorem w159872 (σ : w260135 ≃ₐ[ℚ] w260135) (f : w260135) (h : v820467 (σ f)) : v820467 f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [v629719]

theorem w104808 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (f : w260135) (h : w089941 (σ f)) :
    w089941 f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [w741513, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem w495400 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (f : w260135) (S : Set (ℚ × ℚ))
    (h : w850933 (σ f) (w284285 σ ⁻¹' S)) : w850933 f S := by
  obtain ⟨τ, c₀, hτ, w795580, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [w741513, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact w795580
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t w654578 => by
      rw [w741513]
      exact ht t w654578⟩

theorem w555168 (σ : w260135 ≃ₐ[ℚ] w260135) (h0 : w284285 σ 0 = 0) (f : w260135) (S : Set (ℚ × ℚ))
    (h : w733592 (σ f) (w284285 σ ⁻¹' S)) : w733592 f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (w495400 σ h0 f S h)
  · exact Or.inr (Or.inl (w159872 σ f h))
  · exact Or.inr (Or.inr ⟨w104808 σ h0 f hq, fun hB => hb (w170903 σ h0 f S hB)⟩)

theorem w755516 (σ : w260135 ≃ₐ[ℚ] w260135) (f : w260135) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, w284285 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : w731249 (σ f) S) : w731249 f (w284285 σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = w284285 σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, w507203]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have w837062 : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, w837062, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, w787437, w830813⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', w507203]
    exact hs
  · rw [val, hinv, ← w606511]
    exact w787437
  · rw [val, w606511, hg z]
    exact w830813

end w584956

theorem v412612 : v652689 := by
  intro σ f S h0
  exact ⟨w584956.w606511 σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨w284285 σ.symm, w584956.w507203 σ, w584956.w373755 σ⟩,
    w584956.v922057 σ h0, w584956.w159872 σ f, w584956.w104808 σ h0 f,
    w584956.w555168 σ h0 f S, w584956.w755516 σ f S⟩

end w439130.v648205.w626428
