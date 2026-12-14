module

public import P.M87319
public import P.M93096
public import P.M22454
public import P.M29584
public import P.M86677
public import P.M85138
public import P.M98531

@[expose] public section

noncomputable section
open Polynomial
namespace w883580
open w357961 w904492 w327440

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w360395 {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (w264436 A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold w264436
  rw [w042289.v048871]
  refine forall_congr' fun j => ?_
  have h : v089970 M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show v089970 M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem w223850 (U : ℕ → M.Sub Unit) (e : ℕ) :
    (v347674 U (e + 1)).v663963 (w271316 (1 : K) 0 e) = v347674 (fun j => U (j + 1)) e := by
  have hX : w271316 (1 : K) 0 e = w165934 (X ^ 1 : K[X]) e (e + 1) := by
    rw [w132857]; simp
  ext x
  show v089970 M.W (w271316 (1 : K) 0 e) x ∈ (v347674 U (e + 1)).1 ↔ x ∈ (v347674 (fun j => U (j + 1)) e).1
  rw [hX, w124109]
  simp only [v347674]
  rw [w360395, w360395, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem w078697 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (v272779 g U (e + 1)).v663963 (w271316 (g 0 0) (g 0 1) e) = v272779 g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (w741098 g n).det := fun n => (w879700 hg n).isUnit
  have key : w271316 (g 0 0) (g 0 1) e * w741098 g e = w741098 g (e + 1) * w271316 (1 : K) 0 e := by
    rw [w516821 hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have w415429 : (w741098 g (e + 1))⁻¹ * w271316 (g 0 0) (g 0 1) e = w271316 (1 : K) 0 e * (w741098 g e)⁻¹ := by
    calc (w741098 g (e + 1))⁻¹ * w271316 (g 0 0) (g 0 1) e
        = (w741098 g (e + 1))⁻¹ * (w271316 (g 0 0) (g 0 1) e * w741098 g e) * (w741098 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = w271316 (1 : K) 0 e * (w741098 g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [v272779]
  rw [v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    v747052.Sub.v915491, w415429, ← v747052.Sub.v915491, w223850]

theorem w606270 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (v272779 g U e'').v663963 (w165934 (w881701 g 0 ^ m) e e'') = v272779 g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [w042289.w672041, v747052.Sub.w814341]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (w881701 g 0 ^ m).natDegree + e ≤ e + m := by
      have := w175413.w628479 g 0 m; omega
    rw [pow_succ', ← w042289.w250377 (w881701 g 0) hp (e + (m + 1)), ← v747052.Sub.v915491]
    have hl : w165934 (w881701 g 0) (e + m) (e + (m + 1)) = w271316 (g 0 0) (g 0 1) (e + m) :=
      (w132857 _ _ _).symm
    rw [hl]
    erw [w078697 hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem w627534 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (v272779 g U e'').v663963 (w165934 (w881701 g' 0 ^ m) e e'') = v272779 g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [w042289.w672041, v747052.Sub.w814341]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (w881701 g' 0 ^ m).natDegree + e ≤ e + m := by
      have := w175413.w628479 g' 0 m; omega
    rw [pow_succ', ← w042289.w250377 (w881701 g' 0) hp (e + (m + 1)), ← v747052.Sub.v915491]
    have hl : w165934 (w881701 g' 0) (e + m) (e + (m + 1)) = w271316 (g' 0 0) (g' 0 1) (e + m) :=
      (w132857 _ _ _).symm
    rw [hl]
    erw [w074371 hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem w182437 {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (w648733 : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * w648733 w 0 1 - g 0 1 * w648733 w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (v272779 g U e'').v663963 (w165934 (∏ w ∈ S, w881701 (w648733 w) 0 ^ s w) e e'') = v272779 g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, w042289.w672041, v747052.Sub.w814341]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, w881701 (w648733 w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => w881701 (w648733 w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (w881701 (w648733 w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => w175413.w628479 _ 0 _
      omega
    rw [← w042289.w250377 _ hp e'', ← v747052.Sub.v915491,
      w627534 hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end w883580
