import P.M24050
import P.M26219
import P.M47796

noncomputable section
namespace w403962.w820376.v469580.v534810
open w439130 w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField Module _root_.w351061
  Height V V.w618655
open Fintype (card)

section w075803
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem w299948 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w050707 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [w351061.ht]
  | succ m ih =>
    rw [pow_succ]
    have := w487073.v801307.w748277 (x ^ m) x
    push_cast
    linarith

private theorem w718574 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w487073.v801307.w158926]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := w487073.v801307.w080101 (y a) (∑ i ∈ s, y i)
    linarith

private theorem w069471 (hQ : w439130.V.w618655.w332159 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : v992012 g P) (c : γ → F) (x : ι → F) :
    ht (w002467 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : v992012 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (w002467 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem w739521 (hQ : w439130.V.w618655.w332159 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : w596923 g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (w678977 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold w678977
  rw [Polynomial.eval₂_eq_sum_range]
  refine (w718574 _ _).trans ?_
  have w370961 := w299948 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => w299948 _)
        (Finset.sum_nonneg fun l _ => w299948 _)
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (w002467 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := w487073.v801307.w748277 (w002467 c x (P.coeff i)) (ϑ ^ i)
        have h2 := w069471 hQ (hP.2 i) c x
        have h3 := w050707 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' w370961
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end w075803

def w891831 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem w148895 {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : w439130.V.w618655.w332159 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : v992012 g D) (hP : w596923 g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (w513829 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (w370961 : ht ϑ ≤ g * J) :
    ht (w678977 c x ϑ P / w002467 c x D) ≤ w891831 G g * J := by
  have w632629 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' w632629
  have w268958 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have w091380 := mul_le_mul_of_nonneg_left hA w736210
  have hD' := w069471 hQ hD c x
  have hR := w739521 hQ hP c x ϑ
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w119624 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left w370961 hg0
  have w660186 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (w678977 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left w660186 (by positivity))
  calc ht (w678977 c x ϑ P / w002467 c x D)
        ≤ ht (w678977 c x ϑ P) + ht (w002467 c x D) :=
        w487073.v801307.w879351 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans w091380)
    _ = w891831 G g * J := by unfold w891831; push_cast; ring

end w403962.w820376.v469580.v534810
