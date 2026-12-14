import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w682807

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def w440630 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem w049522 (Z X : w131897 → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    w523928 Z X z = fun α ω => ∑ β, ((w440630 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * w523928 Z X 0 β ω := by
  funext α ω
  cases α <;> simp [w523928, w440630]
  ring

omit [Fact p.Prime] in
theorem w729520 {Z X : w131897 → ZMod (p ^ n)} (h : w369767 fun ω b => w523928 Z X 0 b ω) (z : ZMod (p ^ n)) :
    w369767 fun ω b => w523928 Z X z b ω :=
  h.w461396 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, w523928, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem w145963 {w : Matrix Unit Bool (v608917 p)} (h : (w () false).coeff 0 ≠ 0) : w012146 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem w176953 (y : v608917 p) : w012146 (w306335 y) :=
  w145963 (by simp [w306335])

omit [NeZero p] in
theorem w122554 (r : ℤ) (s : v608917 p) :
    w306335 s * (w440630 r).map (Int.cast : ℤ → v608917 p) = w306335 ((r : v608917 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, w306335, w440630]
  ring

end w682807

open w682807 in
theorem w565335 : w682807 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have w510741 := w729520 hU z
  have pull : ∀ s, ξ (w523928 Z X z) (w306335 s) a = ξ (w523928 Z X 0) (w306335 ((z.val : v608917 p) + s)) a := by
    intro s
    have e := hF.pull (w523928 Z X 0) (w440630 (z.val : ℤ)) (w306335 s) a hU
      (by rw [w049522 Z X z] at w510741; exact w510741) (w176953 s)
    rw [← w049522, w122554] at e
    simpa using e
  have hframe : w012146 (w419834 false t (w306335 (y - (z.val : v608917 p)))) :=
    w145963 (by simp [w419834, w306335])
  have e1 : ξ (w523928 Z X 0) (w306335 y) a = ξ (w523928 Z X z) (w306335 (y - (z.val : v608917 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (w523928 Z X 0) (w306335 ((z.val : v608917 p) + WittVector.teichmuller p ((t⁻¹ : (w702044 p)ˣ) : w702044 p) *
      (y - (z.val : v608917 p)))) a = ξ (w523928 Z X z) (w419834 false t (w306335 (y - (z.val : v608917 p)))) a := by
    rw [← pull, ← hF.unit (w523928 Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (w702044 p)ˣ) : w702044 p)) w510741 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [w419834, w306335, ← mul_assoc, ← map_mul]
    · simp [w419834, w306335]
  have h := (hL z).2 _ a t (w176953 (y - (z.val : v608917 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end w439130.w906888.w565755
