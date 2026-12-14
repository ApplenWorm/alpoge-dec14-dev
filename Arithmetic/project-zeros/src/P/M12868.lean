module

public import P.M40976
public import P.M34966
public import P.M03468
public import P.M44668
public import P.M66954

@[expose] public section

namespace w883580.w129986

theorem w401319 (hB : w110701) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, w779249, w453590⟩ := w822525 hB hχ
  obtain ⟨h, w061861, w678155⟩ := w649534 χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := w241114 (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [w453590 w hw]
    simpa using hd
  obtain ⟨Z, w675658, w025614, hZne⟩ := w065516 0 w061861 w779249 hP w678155
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have w214820 := w238029 (by norm_num) w675658 hL
    (fun w hw => by simpa using w025614 w hw)
  rw [← w214820 hs]
  exact hZne s hs

end w883580.w129986
