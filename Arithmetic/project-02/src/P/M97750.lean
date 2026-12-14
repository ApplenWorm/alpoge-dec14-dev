import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w002403 : w634674 := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS w611627 hp w424931
  have w878357 := hA.mean L Ω t ht
  have w764856 := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have w348002 : ∀ i, w092911 τ (S i) := fun i => w764856.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, v463997 p * w i ≤
      w180682 (ν i) ((S i).map (f i)) + (w180682 τ (S (i + 1)) - w180682 τ (S i)) := by
    intro i hi
    have q := w764856.w720259 τ (f i) (S i) (w348002 i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => v687809 (τ b) (f i) (S i)) ((S i).map (f i)) (w424931 i hi).1 q.1
    have hs : v114827 (w i • p) := v114827.map₂ w878357.both (fun x _ => w i * x) (by simp) hp hp
    have hm := w878357.w327158.mono w878357.both hs d.1 fun b => by
      have := (w424931 i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [w878357.w327158.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (v463997 p) (w i)]
  have hsum : v463997 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, w180682 (ν i) ((S i).map (f i)) + (w180682 τ (S n) - w180682 τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => w180682 τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have w143865 : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := w611627 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end w439130.w902588.v878938
