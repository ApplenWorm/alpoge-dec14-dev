module

public import P.M18736
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace ZMod

private theorem w370723 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ x : (ZMod p)ˣ, f x = ∑ x : ZMod p, f x - f 0 := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) f (Finset.mem_univ 0),
    add_sub_cancel_right]
  exact Finset.sum_bij' (fun x _ => (x : ZMod p))
    (fun y hy => Units.mk0 y (Finset.ne_of_mem_erase hy)) (by simp) (by simp) (by simp)
    (by simp) (by simp)

theorem w370622 {p : ℕ} [Fact p.Prime] {h : ZMod p} (hh : h ≠ 0) :
    w109723 p h 0 = -1 := by
  have hsum : ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (x * h) = 0 := by
    simp [AddChar.sum_mulShift h (isPrimitive_stdAddChar p), hh]
  simp only [w109723, zero_mul, add_zero]
  rw [w370723 (fun y => (stdAddChar : AddChar (ZMod p) ℂ) (h * y))]
  simp only [mul_comm h, hsum, zero_mul, AddChar.map_zero_eq_one, zero_sub]

theorem w608619 {p : ℕ} [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    w109723 p 0 k = -1 := by
  rw [w616003]
  exact w370622 hk

end ZMod
