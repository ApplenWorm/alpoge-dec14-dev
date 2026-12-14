module

public import P.M38174
import P.M65156
import P.M48801
import P.M08474
import P.M37705
import P.M50149
import P.M99317

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w813865 (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma w765707 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    w409022 (w629501 hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def w277314 (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma w815682 {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ w277314 α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      w277314 α β κ δ N (N * (2 * t)) a b := by
  have w979360 : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [w813865, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [w813865, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have w792351 : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have w172155 : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [w813865, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have w557516 : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, w813865, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [w277314, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (w979360 + G2 - w792351 - w172155 + w557516)

private lemma w181466 {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem w262330 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * w365219 τ' d₁ d₂ (P *ᵥ w) =
      s * w365219 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    w365219 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * w365219 τ m₁ m₂ z := by
  obtain ⟨v, w573381⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← w573381] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have w525928 : z + τ *ᵥ m₁ + m₂ = z + v := by rw [w573381]; abel
  have w456038 := w485327 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have w475049 := w485327 hτ' d₁ d₂ (P *ᵥ (z + v))
  have w824431 := w485327 hτ m₁ m₂ z
  rw [hw] at w475049
  rw [w525928] at w824431
  have e2 := w181466 w475049
  have w033666 := w181466 w824431
  have w694113 : w365219 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * w365219 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [w456038, e2, w694113, w033666]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have w736679 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have w649985 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have w831177 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have w005260 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := w121944 hτ' _ _
  have w526792 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := w121944 hN _ _
  have w672972 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [w573381, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * w736679 + (Real.pi * I) * w005260 + (Real.pi * I) * S1 +
      (Real.pi * I) * w649985 + (2 * Real.pi * I) * w831177 + (Real.pi * I) * w526792 + (Real.pi * I) * w672972
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        w365219 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma w512236 {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ w927379 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, w927379, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma w874886 (u v : Fin g → ℤ) : w905737 (u + v) = w905737 u + w905737 v := by
  ext j; simp [w905737]

private lemma w597881 (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = w905737 u ⬝ᵥ w905737 v := by
  simp [dotProduct, w905737]

private lemma w208916 {M : ℕ} (a : Fin g → Fin M) :
    w927379 M a = (M : ℂ)⁻¹ • w905737 (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [w927379, w905737, div_eq_inv_mul]

private lemma w025992 {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • w905737 a + w905737 p) ⬝ᵥ ((M : ℂ)⁻¹ • w905737 b + w905737 q) / 2 -
        ((M : ℂ)⁻¹ • w905737 a) ⬝ᵥ ((M : ℂ)⁻¹ • w905737 b) / 2 +
        ((M : ℂ)⁻¹ • w905737 a + w905737 p) ⬝ᵥ w905737 e =
      ((M : ℂ)⁻¹ • w905737 a) ⬝ᵥ w905737 (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [w874886, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, w597881]
  field_simp
  ring

private theorem w005270 (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        w823174 (M * N) γ → ∃ ε : w935068 g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', w244907 M N c c' → ε c = ε c') ∧
          ∀ τ, w137641 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, w245137⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at w245137; omega
    · exact h
  have w676854 : (M : ℤ) = N * (2 * t) := by rw [w245137]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [w676854, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have w731726 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := w765707 hγ hr0 hA₁ hB₁ hC₁ w731726
  obtain ⟨W, hW⟩ : ∃ W : w935068 g M → ℤ, ∀ c, W c = w277314 α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [w245137, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v w573381 using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := w573381 j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := w815682 h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have w284395 : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, w676854]; linear_combination hk
    have w578897 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [w284395, hsplit, Complex.exp_add, w578897, mul_one]
  have hact := w998996
  set w751243 := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with w539986
  set w708367 := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set w189078 := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with w190810
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with w058356
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, w538174, w239323, w261715, hPQ, w679712⟩ := w359579 hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := w602105 hact w847109
    w982218 hγ hτ
  simp only [w936346, ← w539986, ← hBc, ← w190810, ← w058356, ← hd₁, ← hd₂] at w239323 w261715 hPQ w679712 hs w538174
  set P := (w072645 γ τ)⁻¹ᵀ with hP
  set w536022 := w189078ᵀ * P with w194011
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set w165243 : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with w710571
  set w827376 : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have w038575 : d₁ = w905737 e₁ := by
    ext i
    simp only [hd₁, he₁, w905737]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have w806210 : d₂ = w905737 e₂ := by
    ext i
    simp only [hd₂, he₂, w905737]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have w964064 : Dc *ᵥ w927379 M c.1 - w189078 *ᵥ w927379 M c.2 =
      w927379 M c.1 + w905737 w165243 := by
    rw [w058356, w190810, w512236, w512236]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * w165243 j := by
      rw [w731726, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        w710571, Pi.sub_apply]
      rw [w676854, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, w927379, w905737]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have w754174 : w751243 *ᵥ w927379 M c.2 - w708367 *ᵥ w927379 M c.1 =
      w927379 M c.2 + w905737 w827376 := by
    rw [w539986, hBc, w512236, w512236]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * w827376 j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [w676854, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, w927379, w905737]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : w078386 γ τ *ᵥ (Dc *ᵥ w927379 M c.1 - w189078 *ᵥ w927379 M c.2) +
      (w751243 *ᵥ w927379 M c.2 - w708367 *ᵥ w927379 M c.1) =
      P *ᵥ (τ *ᵥ w927379 M c.1 + w927379 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, w261715, w239323, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * w189078 = w536022 := by
    have h := w679712.eq
    simp only [w194011, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + w536022 * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ w927379 M c.1 - w189078 *ᵥ w927379 M c.2) =
      w927379 M c.1 - w536022 *ᵥ (τ *ᵥ w927379 M c.1 + w927379 M c.2) := by
    have w791086 : Pᵀ * Dc = 1 - w536022 * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, w791086, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [w964064, w754174] at hx
  rw [w964064] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ w536022 *ᵥ w))) *
      w365219 (w078386 γ τ) d₁ d₂ (P *ᵥ w) = s * w365219 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := w262330 hτ.1 hTs.1 w679712 d₁ d₂ s hs'
    (w927379 M c.1) (w927379 M c.2) _ _ z hx hy
  have hx1 : w927379 M c.1 + w905737 w165243 + w905737 e₁ =
      w927379 M c.1 + w905737 (w165243 + e₁) := by rw [w874886, add_assoc]
  have hy1 : w927379 M c.2 + w905737 w827376 + w905737 e₂ =
      w927379 M c.2 + w905737 (w827376 + e₂) := by rw [w874886, add_assoc]
  rw [w038575, w806210, hx1, hy1, w232108, w640359,
    w208916 c.1, w208916 c.2, w025992 hM] at hgen
  rw [show w004090 γ τ = w078386 γ τ from rfl, w824486,
    w824486, w208916 c.1, w208916 c.2]
  have w292249 : W c = w165243 ⬝ᵥ b - a ⬝ᵥ w827376 + (M : ℤ) * (w165243 ⬝ᵥ w827376) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((w165243 ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨w165243 ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • w905737 a) ⬝ᵥ w905737 (w827376 + e₂))))
  rw [hgen]
  simp only [w292249, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma w098994 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w242663 : τ₀.IsSymm) : w730529 τ₀ (w503927 (τ - τ₀)) = τ := by
  change τ₀ + w708874 (w503927 (τ - τ₀)) = τ
  rw [w475054 (hτ.sub w242663)]
  abel

private lemma w725930 : Continuous (w503927 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold w503927
  split_ifs <;> fun_prop

private theorem w793007 (M : ℕ) (c : w935068 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c)
      {x | w137641 x.1} := by
  intro x₀ hx₀
  have w235412 : w137641 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := w049857 g M x₀.1 w235412
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (w574215 g → ℂ) × (Fin g → ℂ) :=
    fun x => (w503927 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (w725930.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : w503927 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [w503927]
  have hmem : φ x₀ ∈ Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : w137641 x.1 := hx
    simp only [Function.comp_apply, φ, w098994 hx'.1 w235412.1]
  · simp only [Function.comp_apply, φ, w098994 w235412.1 w235412.1]

private lemma w653903 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (fun τ => (w072645 γ τ)⁻¹) τ₀ := by
  have hu := (w998996 g γ hγ τ₀ w242663).1
  have hd : Continuous (w072645 γ) := by
    unfold w072645
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma w475134
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (fun τ => (w072645 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (w653903 hγ w242663)

private lemma w947891 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (w004090 γ) τ₀ := by
  have hn : Continuous (w067932 γ) := by
    unfold w067932
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (w653903 hγ w242663))

private theorem w384684 {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : w935068 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, w137641 τ → ∀ z c,
      w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c) :
    ContinuousOn S {τ | w137641 τ} := by
  intro τ₀ w242663
  have w952422 : w137641 τ₀ := w242663
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := w982218 g M τ₀ w952422 c₀
  have hθ := w793007 M c₀
  have hP := w475134 hγ w952422
  have hden : ContinuousWithinAt (fun τ => w304546 M τ z₀ c₀) {τ | w137641 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) w952422)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have w495259 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have w428092 : ContinuousAt (fun τ => (w004090 γ τ, (w072645 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (w947891 hγ w952422).prodMk (w495259.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | w137641 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c₀)
      (f := fun τ => (w004090 γ τ, (w072645 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (w998996 g γ hγ τ₀ w952422).2.1) w428092.continuousWithinAt
      (fun τ (hτ : w137641 τ) => (w998996 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have w354342 := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | w137641 τ})
  have w713276 : ∀ᶠ τ in nhdsWithin τ₀ {τ | w137641 τ}, w304546 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((w354342.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [w713276, self_mem_nhdsWithin] with τ hτ w438600
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ w438600 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ w952422 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem w368631 : w756212 := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := w005270 g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : w137641 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, w137641 τ → S τ ≠ 0 ∧ ∀ z c,
      w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := w384684 hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (w072645 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (w072645 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (w475134 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((w475134 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end w439130.w611278
