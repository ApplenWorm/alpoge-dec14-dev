module
public import P.M49157
public import P.M91956
public import P.M27063
public import P.M06244

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w812311 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, w365219 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * w365219 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    w365219 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * w365219 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have w456038 := w485327 hτ' x y 0
  have w475049 := w485327 hτ m₁ m₂ 0
  simp only [zero_add] at w456038 w475049
  rw [hx] at w456038
  rw [← hw] at w475049
  have w221939 : w365219 τ' 0 0 (P *ᵥ w) =
      s * w365219 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [w456038, w475049, w221939]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have w649985 : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have w831177 : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, w649985, w831177]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * w365219 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * w365219 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev w579324 (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma w441706 {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    w905737 (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [w905737, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma w566723 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : w823174 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ s : ℂ,
      w201275 γ τ s →
        w365219 (w004090 γ τ) (w579324 u) (w579324 v) 0 =
          ε * s * w365219 τ (w579324 u) (w579324 v) 0 := by
  set w751243 := w936346 γ.toBlocks₁₁ with w539986
  set w708367 := w936346 γ.toBlocks₁₂ with hBc
  set w189078 := w936346 γ.toBlocks₂₁ with w190810
  set Dc := w936346 γ.toBlocks₂₂ with w058356
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      w936346 (X - 1) = w936346 X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [w936346, h]
  have w000881 : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set w392221 : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have w053627 : ∀ i, 2 ∣ w392221 i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (w000881 _ hD u i) (w000881 _ hC v i)
  have w667311 : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (w000881 _ hA v i) (w000881 _ hB u i)
  set k : Fin g → ℤ := fun i => w392221 i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := w579324 u + w905737 k with w099048
  set y : Fin g → ℂ := w579324 v + w905737 l with w198322
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = w936346 X *ᵥ w579324 p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, w936346, Matrix.map_apply, w579324]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ w579324 u - w189078 *ᵥ w579324 v := by
    rw [w099048, w441706 w053627]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, w058356, w190810]
    simp only [Pi.sub_apply, w579324]
    ring
  have w446436 : y = w751243 *ᵥ w579324 v - w708367 *ᵥ w579324 u := by
    rw [w198322, w441706 w667311]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, w539986, hBc]
    simp only [Pi.sub_apply, w579324]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ w905737 l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - w579324 u ⬝ᵥ w579324 v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨w297726, -, hP₁, hP₂, hQ, hN⟩ := w359579 w998996 hγ hτ
  have hs' : ∀ w, w365219 (w078386 γ τ) 0 0 ((w072645 γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (w189078ᵀ * (w072645 γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * w365219 τ 0 0 w := fun w => hs w
  change w365219 (w078386 γ τ) (w579324 u) (w579324 v) 0 = _
  generalize (w072645 γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize w078386 γ τ = τ' at hs' hP₁ hP₂ w297726 ⊢
  have w528673 : Pᵀ * w189078 = w189078ᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have w717004 : Pᵀ * Dc + Pᵀ * w189078 * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have w883164 : Pᵀ * Dc = 1 - w189078ᵀ * P * τ := by
    rw [← w717004, ← w528673]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ w579324 u + w579324 v) := by
    rw [hxe, w446436, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = w579324 u - (w189078ᵀ * P) *ᵥ (τ *ᵥ w579324 u + w579324 v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, w883164, w528673]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := w812311 hτ.1 w297726.1 s hs' _ _ x y hx hy
  have hshift : w365219 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ w905737 l)) * w365219 τ' (w579324 u) (w579324 v) 0 := by
    rw [w198322, w640359, w099048, w232108]
  have hfin : w365219 τ' (w579324 u) (w579324 v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ w905737 l))) * w365219 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma w898811 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g 2) :
    w667951 2 τ c = w365219 τ (w579324 fun j => ((c.1 j : ℕ) : ℤ))
      (w579324 fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold w667951
  rw [w824486]
  congr 1 <;> ext j <;> simp [w927379, w579324]

private lemma w379939 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    τ ∈ w069772 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma w129018 : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have w428092 : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [w428092]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma w620940 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (w004090 γ) {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} := by
  intro τ hτ
  have w557112 : IsUnit (w105714 γ τ).det := (w998996 g γ hγ τ hτ).1
  have hden : Continuous (w105714 γ) := by
    unfold w105714
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (w105714 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (w105714 γ τ).det := by
      have := NormedRing.inverse_continuousAt w557112.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (w004090 γ) τ := by
    unfold w004090
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem w897104 : w728083 := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, w245098⟩ :=
    w401335 w998996 g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : w935068 g 2 => w566723 hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, w137641 τ → ∀ s, w201275 γ τ s → ∀ c,
      w667951 2 (w004090 γ τ) c = ε c * s * w667951 2 τ c := by
    intro τ hτ s hs c
    rw [w898811, w898811]
    exact hε c τ hτ s hs
  have w557112 : ∀ τ, w137641 τ → (w105714 γ τ).det ≠ 0 := fun τ hτ =>
    (w998996 g γ hγ τ hτ).1.ne_zero
  set T : Matrix (w935068 g 2) (w935068 g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have w704948 : S.Finite := Finset.finite_toSet _
  have w107972 : ∀ τ, w137641 τ → ∀ s, w201275 γ τ s →
      s ^ 2 / (w105714 γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, w004599, hrel⟩ := w245098 τ hτ
    have hd := w557112 τ hτ
    have w104903 : h ^ 2 = (w105714 γ τ).det := w004599
    have w767044 : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← w104903]; ring)
    set V : w935068 g 2 → ℂ := fun c => w667951 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := w987760 g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have w433252 : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) w767044]
      linear_combination -e
    have w441061 : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have w890153 : (Matrix.scalar (w935068 g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, w890153, w433252, sub_self]
    have w090100 : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, w441061⟩
    have w432456 : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact w090100
    have : s ^ 2 / (w105714 γ τ).det = (s / h) ^ 2 := by
      rw [← w104903]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, w432456, rfl⟩
  have huniq : ∀ τ, w137641 τ → ∀ s s', w201275 γ τ s → w201275 γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := w987760 g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : w137641 τ then
    (w497556 hγ h2 hτ).choose ^ 2 / (w105714 γ τ).det else 0 with w517647
  have hF : ∀ τ (hτ : w137641 τ) s, w201275 γ τ s →
      F τ = s ^ 2 / (w105714 γ τ).det := by
    intro τ hτ s hs
    rw [w517647]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (w497556 hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (w105714 γ τ).det := by
    unfold w105714
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | w137641 τ} := by
    intro τ₀ w242663
    obtain ⟨c₀, hc₀⟩ := w987760 g 2 (dvd_refl 2) two_pos τ₀ w242663
    have w103763 : ContinuousOn (fun τ => w667951 2 τ c₀) {τ | w137641 τ} :=
      ((w374290 g 2).1 c₀).2.mono fun τ hτ => w379939 hτ
    have w823608 : ContinuousOn (fun τ => w667951 2 (w004090 γ τ) c₀) {τ | w137641 τ} :=
      ((w374290 g 2).1 c₀).2.comp (w620940 hγ)
        fun τ hτ => w379939 (w998996 g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (w667951 2 (w004090 γ τ) c₀ / (ε c₀ * w667951 2 τ c₀)) ^ 2 /
        (w105714 γ τ).det with w281082
    have hG : ContinuousWithinAt G {τ | w137641 τ} τ₀ :=
      (((w823608 τ₀ w242663).div (continuousWithinAt_const.mul (w103763 τ₀ w242663))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (w557112 τ₀ w242663)
    have hFG : ∀ τ, w137641 τ → w667951 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ w713276
      obtain ⟨s, -, hs⟩ := w497556 hγ h2 hτ
      rw [hF τ hτ s hs, w281082]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * w667951 2 τ c₀ / (ε c₀ * w667951 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) w713276)]; ring
      rw [hq]
    have w713276 : ∀ᶠ τ in nhdsWithin τ₀ {τ | w137641 τ}, w667951 2 τ c₀ ≠ 0 :=
      (w103763 τ₀ w242663).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have w000881 : F =ᶠ[nhdsWithin τ₀ {τ | w137641 τ}] G := by
      filter_upwards [self_mem_nhdsWithin, w713276] with τ hτ w159317
      exact hFG τ hτ w159317
    exact hG.congr_of_eventuallyEq w000881 (hFG τ₀ w242663 hc₀)
  have w517240 : w137641 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | w137641 τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := w497556 hγ h2 hτ
    rw [hF τ hτ s hs]
    exact w107972 τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := w129018.isPreconnected.constant_of_mapsTo w704948.isDiscrete hcont hmaps hτ w517240
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (w557112 τ hτ)]

end w439130.w611278

