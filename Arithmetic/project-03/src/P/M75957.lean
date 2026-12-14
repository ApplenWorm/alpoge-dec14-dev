module
public import P.M11434

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w261668 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    v818239 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  have h : w126728 x = Height.mulHeight x := by
    rw [NumberField.mulHeight_eq hx]
    rfl
  rw [v818239, h, Height.logHeight_eq_log_mulHeight]

private theorem w044503 {m : ℕ} {ι : Type} (s : Finset ι) (y : ι → Fin m → K) :
    Height.logHeight (∏ k ∈ s, y k) ≤ ∑ k ∈ s, Height.logHeight (y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Height.logHeight_one]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (Height.logHeight_mul_le _ _).trans (by linarith)

private theorem w605194 {n : ℕ} (a : Fin (n + 1) → K) :
    Height.logHeight (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) ≤
      n * Height.logHeight a := by
  have e : (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) =
      ∏ k : Fin n, a ∘ fun i : Fin (n + 1) => i.succAbove k := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [e]
  refine (w044503 _ _).trans ?_
  calc ∑ k : Fin n, Height.logHeight (a ∘ fun i : Fin (n + 1) => i.succAbove k)
      ≤ ∑ _k : Fin n, Height.logHeight a :=
        Finset.sum_le_sum fun k _ => Height.logHeight_comp_le _ _
    _ = n * Height.logHeight a := by simp

theorem w241613 : w776309 := by
  intro K _ _ n a x ha
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have ha0 : a ≠ 0 := fun h => ha 0 (congrFun h 0)
  have hA : 0 ≤ v818239 a := by
    rw [w261668 ha0]
    exact div_nonneg (Height.logHeight_nonneg a) hd.le
  refine ⟨hA, ?_⟩
  by_cases hx : x = 0
  · have e : (fun i => a i * x i) = x := by
      funext i
      simp [hx]
    rw [e]
    have : (0 : ℝ) ≤ n * v818239 a := mul_nonneg (Nat.cast_nonneg n) hA
    linarith
  have hax : (fun i => a i * x i) ≠ 0 := by
    intro h
    apply hx
    funext i
    have h' := congrFun h i
    simp only [Pi.zero_apply, mul_eq_zero] at h' ⊢
    exact h'.resolve_left (ha i)
  rw [w261668 hx, w261668 hax, w261668 ha0]
  have hP : (∏ j, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have hxe : x = ((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) *
      fun i => a i * x i := by
    funext i
    have hi : (∏ j, a j) = a i * ∏ k : Fin n, a (i.succAbove k) := Fin.prod_univ_succAbove a i
    have hci : (∏ k : Fin n, a (i.succAbove k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => ha _
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hi, mul_inv]
    calc x i = ((a i)⁻¹ * a i) * ((∏ k : Fin n, a (i.succAbove k))⁻¹ * ∏ k : Fin n, a (i.succAbove k)) *
          x i := by rw [inv_mul_cancel₀ (ha i), inv_mul_cancel₀ hci]; ring
      _ = _ := by ring
  have key : Height.logHeight x ≤
      Height.logHeight (fun i => a i * x i) + n * Height.logHeight a := by
    calc Height.logHeight x
        = Height.logHeight (((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) *
            fun i => a i * x i) := congrArg _ hxe
      _ ≤ Height.logHeight ((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) +
            Height.logHeight (fun i => a i * x i) := Height.logHeight_mul_le _ _
      _ = Height.logHeight (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) +
            Height.logHeight (fun i => a i * x i) := by
          rw [Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hP)]
      _ ≤ n * Height.logHeight a + Height.logHeight (fun i => a i * x i) := by
          have := w605194 a
          linarith
      _ = Height.logHeight (fun i => a i * x i) + n * Height.logHeight a := by ring
  have e2 : Height.logHeight (fun i => a i * x i) / (Module.finrank ℚ K : ℝ) +
      n * (Height.logHeight a / (Module.finrank ℚ K : ℝ)) =
      (Height.logHeight (fun i => a i * x i) + n * Height.logHeight a) / (Module.finrank ℚ K : ℝ) := by
    ring
  rw [e2]
  exact div_le_div_of_nonneg_right key hd.le

end w439130.v447140.v804606
