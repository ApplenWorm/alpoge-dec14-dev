module
public import P.M43861

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w776309 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ v818239 a ∧ v818239 x ≤ v818239 (fun i => a i * x i) + n * v818239 a

def w012210 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem w120426 {A : ℕ → ℕ → ℕ → ℕ} (hN : w518217 A) (hC : w776309) (hB : w895455) :
    w988311 (w012210 A) := by
  intro n d t hn K _ _ hd a x ha hsum w867565
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum w867565
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [w802410] at hAD; linarith
  have hcast : (w012210 A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [w012210]; push_cast; ring
  rw [hcast]
  have w671926 : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + v818239 a) := mul_le_mul_of_nonneg_left (by linarith) w671926
  have h2 : (n : ℝ) * v818239 a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + v818239 a) :=
    mul_le_mul_of_nonneg_left (by linarith) w143865
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + v818239 a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + v818239 a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + v818239 a) := by
    ring
  rw [e1]
  linarith

theorem w620935 (h : w343276) (hC : w776309) (hB : w895455) : w430800 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    w120426 hW hC hB⟩

end w439130.v447140.v804606
