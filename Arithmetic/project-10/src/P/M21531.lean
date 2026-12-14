module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w411796.symm {W W' : WeierstrassCurve ℤ_[p]} (h : w411796 W W') :
    w411796 W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem w411796.w339360 {W W' : WeierstrassCurve ℤ_[p]} (h : w411796 W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem w411796.w552608 {W W' : WeierstrassCurve ℤ_[p]} (h : w411796 W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem w022120.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ w099321 : ℕ} (h : w022120 W j₁ j₂ j₃ j₄ w099321)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ w099321 := by omega) :
    w022120 W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem w233671.v375454 {W : WeierstrassCurve ℤ_[p]} (h : w233671 W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have w207071 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have w788767 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, w207071, w788767]; ring
  · rw [c₄, hb₂, w207071]; ring

private theorem w022120.w013419 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 1 2 2 3) : w233671 W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    w022120.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem w022120.w355430 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem w022120.w687881 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem w022120.w763018 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem w022120.w583944 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ w416330 W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [w416330, h₂, h₄, h₆]; ring

private def w699483 (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => w233671 W
  | 2 => w233671 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => w233671 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => w022120 W 1 1 2 2 3
  | 5 => w022120 W 1 1 2 3 4
  | 6 => w022120 W 1 2 2 3 4
  | 7 => w022120 W 1 2 3 3 5
  | 8 => w022120 W 1 2 3 4 5
  | _ + 9 => w022120 W 1 2 3 4 6

private theorem w699483.v814460 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, w699483 W (i + 1) → w699483 W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨w022120.w013419 h,
      (pow_dvd_pow _ (by norm_num)).trans (h : w022120 W 1 1 2 2 3).2.2.2.2,
      w022120.w355430 h⟩
  | 4, h => w022120.mono (j₄ := 3) (w099321 := 4) h
  | 5, h => w022120.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => w022120.mono (j₃ := 3) (j₄ := 3) (w099321 := 5) h
  | 7, h => w022120.mono (j₄ := 4) (w099321 := 5) h
  | 8, h => w022120.mono (w099321 := 6) h
  | _ + 9, h => h

private theorem w699483.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : w699483 W j)
    (hij : i ≤ j) : w699483 W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (w699483.v814460 h) (by omega)

private def v538031 : w594332 → ℕ
  | .w316087 _ => 0
  | .w795114 => 1
  | .w832021 => 2
  | .w312668 => 3
  | .w401001 0 => 4
  | .w401001 (_ + 1) => 5
  | .w164508 => 6
  | .w254273 => 7
  | .w977806 => 8

private theorem w991492 (κ : w594332) : v538031 κ ≤ 8 := by
  unfold v538031; split <;> omega

private theorem w307979 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : w594332}, w727919 W κ → w699483 W (v538031 κ)
  | .w316087 _, _ => trivial
  | .w795114, h => h.1
  | .w832021, h => ⟨h.1, h.2.1⟩
  | .w312668, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .w401001 0, h => h.1
  | .w401001 (_ + 1), h => w022120.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .w164508, h => h.1
  | .w254273, h => h.1
  | .w977806, h => h.1

private theorem w915982 (hcusp : w089260) (w667676 : w131688)
    (w629714 : w723266) {W W' : WeierstrassCurve ℤ_[p]} (hT : w411796 W' W) :
    ∀ {κ : w594332}, w727919 W κ → ¬ w699483 W' (v538031 κ + 1)
  | .w316087 n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := w233671.v375454 (W := W') h'
    rw [← hT.w339360] at hΔ
    rw [← hT.w552608] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .w795114, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .w832021, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .w312668, h, h' => by
    obtain ⟨hc, w720244, w960011⟩ : w699483 W' 3 := w699483.v814460 h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 w720244 w960011 (w022120.w687881 h'))
  | .w401001 0, h, h' => h.2 ((w667676 p W' W hT).1 (w022120.mono h') h.1
      (w022120.w583944 h'))
  | .w401001 (_ + 1), h, h' => h.1.2 ((w667676 p W' W hT).2 (w022120.mono h')
      (w022120.mono h.1.1) (h' : w022120 W' 1 2 2 3 4).2.1)
  | .w164508, h, h' => h.2 ((w629714 p W' W hT).1 (w022120.mono h') h.1
      (w022120.w763018 h'))
  | .w254273, h, h' => h.2 ((w629714 p W' W hT).2.1 (w022120.mono h') h.1
      (h' : w022120 W' 1 2 3 4 5).2.2.2.1)
  | .w977806, h, h' => h.2 ((w629714 p W' W hT).2.2 (w022120.mono h') h.1
      (h' : w022120 W' 1 2 3 4 6).2.2.2.2)

private theorem w213565.w926005 {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : w213565 W m)
    (hnm : n < m) : w213565 W n ∧ ¬ w195938 W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨w022120.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold w195938
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem w392676 {W W' : WeierstrassCurve ℤ_[p]} (hT : w411796 W W') {n m : ℕ}
    (h : w727919 W (.w316087 n)) (h' : w727919 W' (.w316087 m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.w339360] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem w900378 (w254445 : w848555) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : w411796 W W') {n m : ℕ} (h : w727919 W (.w401001 (n + 1)))
    (h' : w727919 W' (.w401001 (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := w213565.w926005 h'.1 (n := n + 1) (by omega)
  h''.2 (w254445 p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem w704800 : w761213 := by
  intro hcusp w667676 w629714 w254445 p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => w915982 hcusp w667676 w629714 hT' hW
    (w699483.mono (j := 9) h (by have := w991492 κ; omega))⟩
  rcases lt_trichotomy (v538031 κ) (v538031 κ') with hlt | heq | hlt
  · exact (w915982 hcusp w667676 w629714 hT' hW
      (w699483.mono (w307979 hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [v538031] at heq <;> first | rfl | omega | skip
    · rw [w392676 hT hW hW']
    · rw [le_antisymm (not_lt.1 (w900378 w254445 hT' hW' hW))
        (not_lt.1 (w900378 w254445 hT hW hW'))]
  · exact (w915982 hcusp w667676 w629714 hT hW'
      (w699483.mono (w307979 hW) hlt)).elim

end w387988.w007212
