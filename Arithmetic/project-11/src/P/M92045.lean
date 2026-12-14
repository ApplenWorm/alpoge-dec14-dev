import P.M41134
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def w971348 (α : v174850 fun _ : Fin N => m + 1) : v174850 fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def w672216 (α : v174850 fun _ : Fin N => m + 1) : v174850 fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (w235108 m j₁ j₂ w)

variable {m j₁ j₂}

private theorem w110079 (α : v174850 fun _ : Fin N => m + 1) (w : v973332 fun _ : Fin 2 => m + 1) :
    w672216 m j₁ j₂ α w = α (w235108 m j₁ j₂ w) := rfl

private theorem w624081 (α β : v174850 fun _ : Fin N => m + 1) :
    w672216 m j₁ j₂ (α + β) = w672216 m j₁ j₂ α + w672216 m j₁ j₂ β := by
  ext w
  simp only [w110079, Finsupp.coe_add, Pi.add_apply]

private theorem w794650 : w672216 m j₁ j₂ (0 : v174850 fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [w110079, Finsupp.coe_zero, Pi.zero_apply]

private theorem w704413 (α β : v174850 fun _ : Fin N => m + 1) :
    w971348 m j₁ j₂ (α + β) = w971348 m j₁ j₂ α + w971348 m j₁ j₂ β := by
  unfold w971348
  exact Finsupp.filter_add

private theorem w348217 : w971348 m j₁ j₂ (0 : v174850 fun _ : Fin N => m + 1) = 0 := by
  unfold w971348
  exact Finsupp.filter_zero _

private theorem w096996 (v : v973332 fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    w235108 m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [w235108, h]) rfl)

private theorem w508936 (v : v973332 fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    w235108 m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [w235108, h]) rfl)

private theorem w604463 (w : v973332 fun _ : Fin 2 => m + 1) :
    (w235108 m j₁ j₂ w).1.1 = j₁ ∨ (w235108 m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [w235108]
  · right; simp [w235108]

private theorem w423968 (h12 : j₁ ≠ j₂) : Function.Injective (w235108 m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem w193662 (h12 : j₁ ≠ j₂) (v : v973332 fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    w672216 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [w110079]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [w096996 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have w713276 : w235108 m j₁ j₂ w ≠ v := fun e =>
      hw (w423968 h12 (e.trans (w096996 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm w713276)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem w099188 (h12 : j₁ ≠ j₂) (v : v973332 fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    w672216 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [w110079]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [w508936 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have w713276 : w235108 m j₁ j₂ w ≠ v := fun e =>
      hw (w423968 h12 (e.trans (w508936 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm w713276)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem w098078 (v : v973332 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    w672216 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have w713276 : w235108 m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact w604463 w)
  simp [w110079, Finsupp.single_apply, w713276, Ne.symm w713276]

private theorem w540357 (v : v973332 fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    w971348 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold w971348
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem w396318 (v : v973332 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    w971348 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold w971348
  exact Finsupp.filter_single_of_pos _ h

private theorem w922496 (h12 : j₁ ≠ j₂) {α β : v174850 fun _ : Fin N => m +
    1}
    (hi : w672216 m j₁ j₂ α = w672216 m j₁ j₂ β) (ho : w971348 m j₁ j₂ α = w971348 m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (w235108 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (w235108 m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [w096996 v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (w235108 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (w235108 m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [w508936 v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [w971348, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem w010182 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem w750730 {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section w504285
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem w860816 (v : v973332 fun _ : Fin N => m + 1) :
    w795895 m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [w795895, aeval_X]

private theorem w125164 (h12 : j₁ ≠ j₂) (v : v973332 fun _ : Fin N => m + 1) (k : ℕ) :
    w795895 m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (w672216 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (w971348 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, w860816]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, w193662 h12 v h1, w540357 v (Or.inl h1),
      w010182, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, w099188 h12 v h2, w540357 v (Or.inr h2),
        w010182, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, w098078 v (not_or.mpr ⟨h1, h2⟩), w396318 v
        (not_or.mpr ⟨h1, h2⟩),
        w010182, map_one, one_mul, X_pow_eq_monomial]

private theorem w375418 (h12 : j₁ ≠ j₂) (α : v174850 fun _ : Fin N => m + 1) :
    w795895 m j₁ j₂ K (monomial α 1) =
      C (monomial (w672216 m j₁ j₂ α) 1) * monomial (w971348 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [w794650, w348217, w010182, map_one, mul_one]
  | add α β hα hβ =>
    simp only [w624081, w704413, w750730, map_mul, hα, hβ]
    ring
  | single v k => exact w125164 h12 v k

private theorem w794077 (h12 : j₁ ≠ j₂) (α : v174850 fun _ : Fin N => m + 1) (c : K) :
    w795895 m j₁ j₂ K (monomial α c) =
      C (monomial (w672216 m j₁ j₂ α) c) * monomial (w971348 m j₁ j₂ α) 1 := by
  have e : (monomial α c : v129527 K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : w795895 m j₁ j₂ K (C c) = C (C c) := by
    simp only [w795895, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, w375418 h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem w979619 (h12 : j₁ ≠ j₂) (b : v174850 fun _ : Fin N => m + 1) (P : v129527 K fun _ :
    Fin N => m + 1) :
    w808983 m j₁ j₂ K b P = ∑ α ∈ P.support,
      if w971348 m j₁ j₂ α = b then monomial (w672216 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold w808983
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [w794077 h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end w504285

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem w364698 (w : v973332 fun _ : Fin 2 => m + 1) (k : ℕ) :
    v957260 p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [v957260, w269440, Finsupp.weight_single]

private theorem w321264 (h12 : j₁ ≠ j₂) (α : v174850 fun _ : Fin N => m + 1) :
    v957260 p (1 : Fin N → ℝ) α = v957260 p (1 : Fin 2 → ℝ) (w672216 m j₁ j₂ α) +
      (w516728 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [v957260, w516728, w794650]
  | add α β hα hβ =>
    simp only [v957260, w516728, w624081, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : v957260 p (1 : Fin 2 → ℝ) (w672216 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [w193662 h12 v h1]
        exact w364698 _ k
      rw [hi]
      simp [v957260, w516728, w476266, w269440, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : v957260 p (1 : Fin 2 → ℝ) (w672216 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [w099188 h12 v h2]
          exact w364698 _ k
        rw [hi]
        simp [v957260, w516728, w476266, w269440, Finsupp.weight_single, h2] <;> ring
      · rw [w098078 v (not_or.mpr ⟨h1, h2⟩)]
        simp [v957260, w516728, w476266, w269440, Finsupp.weight_single, h1, h2] <;> ring

private theorem w258811 (α : v174850 fun _ : Fin N => m + 1) :
    w516728 m j₁ j₂ p (w971348 m j₁ j₂ α) = w516728 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [w348217]
  | add α β hα hβ =>
    simp only [w516728, w704413, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [w540357 v h]
      simp [w516728, w476266, Finsupp.weight_single, h]
    · rw [w396318 v h]
end Weights

theorem w875586 : w687895 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [w979619 h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold w548977
      rw [monomial_mem_restrictSupport]
      left
      have w795580 : v957260 p (1 : Fin N → ℝ) α = γ := by
        unfold w548977 at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [w321264 h12 α, ← w258811, hb] at w795580
      show v957260 p (1 : Fin 2 → ℝ) (w672216 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, w159613⟩ := P.support.exists_min_image (w516728 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨w971348 m j₁ j₂ α₀, fun v w573381 => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold w971348 at w573381
      rw [Finsupp.support_filter, Finset.mem_filter] at w573381
      exact not_or.mp w573381.2
    · rw [w258811]
      exact w159613 a ha
    · have e := congrArg (fun q : v129527 K fun _ : Fin 2 => m + 1 => q.coeff (w672216 m j₁ j₂ α₀)) h0
      rw [w979619 h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ w713276
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact w713276 (w922496 h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end w403962.w560503
