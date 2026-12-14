import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section w630204
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem w282860 {Q : v129527 K dep} {γ γ' : ℝ} (h : Q ∈ w271546 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private theorem w504994 : (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  simpa using w539713 (p := p) (ω := 1) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0

private theorem w198412 {S T C V : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1) (hT : T ∈ w271546 p dep K 1 1)
    (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ w271546 p dep K 1 2 := w282860 (w294710 hS hT) (by norm_num)
  have w634210 : C * V ∈ w271546 p dep K 1 2 := w282860 (w294710 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ w271546 p dep K 1 2 := Submodule.add_mem _ hST w634210
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, w282860 (w539713 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        w282860 (w539713 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G w997838 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, w791227, e₂⟩ := w997838
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (w282860 (w294710 hS hα₁) ?_) (w282860 (w294710 w634210 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (w282860 (w294710 hST hβ₁) ?_) (w282860 (w294710 hC w791227) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem w080378 {B : v129527 K dep} (hB : B ∈ w271546 p dep K 1 2) (N : ℕ) :
    ∃ γ : v129527 K dep, γ ∈ w271546 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ w271546 p dep K 1 2 :=
    Submodule.add_mem _ (w282860 w504994 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (w282860 hγ (by push_cast; linarith))
      (w282860 (w539713 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem w481887 {S T C V B : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1) (hT : T ∈ w271546 p dep K 1 1)
    (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ w271546 p dep K 1 2 :=
    Submodule.add_mem _ (w282860 (w294710 hS hT) (by norm_num)) (w282860 (w294710 hC hV) (by norm_num))
  have hB' : B ∈ w271546 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (w282860 w504994 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := w198412 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := w080378 hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (w282860 hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem w693008 (v : v973332 dep) (k : ℕ) (hk : (k : ℝ) * w269440 p v ≤ 1) :
    (X v ^ k : v129527 K dep) ∈ w271546 p dep K 1 1 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold v957260
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end w630204

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem w999666 (hn : 0 < n) (l : w056039 ι φ s) :
    (w317477 p (fun _ : w056039 ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n) := by
  simp only [w317477, WittVector.coeff_mk]
  exact dif_pos hn

private theorem w380712 (hn : 0 < n) (l : w056039 ι φ s) :
    (X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n) ^ p ^ (n - 1) : v129527 K fun _ : w056039 ι φ s => n) ∈
      w271546 p (fun _ : w056039 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine w693008 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem w775501 : w861151 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  haveI : CharP (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (w080701.w702044 p)) p
  haveI : ExpChar (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : w056039 ι φ s → v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n)
  have w640775 : w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) = x (w147868 j f 0) ^ p ^ (n - 1) := by
    rw [w199037, aeval_X, w999666 p (w080701.w702044 p) hn]
    rfl
  have w108427 : w858058 p (w080701.w702044 p) n hn = x w568198 ^ p ^ (n - 1) := rfl
  have w712491 : w913770 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1 := rfl
  have hcoeff : (w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (w147868 j f 2) * x w568198 + x (w147868 j f 3) * x (w147868 j f 0) - 1 := by
    have e : (w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p))
          (X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1 : MvPolynomial (w056039 ι φ s) ℤ)) := by
      rw [w307856, w712491]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) l) = x l :=
      fun l => w999666 p (w080701.w702044 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (w147868 j f 2) ^ p ^ (n - 1) * w858058 p (w080701.w702044 p) n hn +
        x (w147868 j f 3) ^ p ^ (n - 1) * w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) - 1 := by
    rw [hcoeff, w640775, w108427, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 1 :=
    fun l => w380712 p (w080701.w702044 p) hn l
  have hT : w858058 p (w080701.w702044 p) n hn ∈ w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 1 := hx w568198
  have hV : w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) ∈ w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 1 := by
    rw [w640775]
    exact hx _
  exact w481887 (hx _) hT (hx _) hV hB a G

end w439130.E.w735106
