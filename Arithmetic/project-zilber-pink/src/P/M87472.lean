import P.M89270
import P.M34713
import P.M79764

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace w399838.w930260.w822690
open w810138.N
variable [Sc]
theorem w587943 (g : ℕ) : w588642 (w943200 g) (w943200 (v040221 g)) 9999 := by unfold v040221; infer_instance
theorem w147498 (g : ℕ) : w588642 (w943200 g) (w943200 (w299695.w499190 g)) (v836415 1) := by
  have b : w588642 (w943200 g) (w943200 (g + 99)) 99 := inferInstance
  have : w588642 (w943200 g) (w943200 (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (w317782 1 99 R).symm)⟩
  unfold w299695.w499190
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem w648373 (g n : ℕ) : w588642 ((w943200 g).v873474 (w943200 n)) (w943200 (w023402 g n)) (v836415 1) := by
  have r := w587943 g
  unfold w023402 w969275 w756520 w208090 w413882 w530582 w111859
  generalize v040221 g = x at r
  infer_instance
theorem v040221 (h : w679189) : w883958 := fun g => .up (.intro (1 / w810138.N.v040221 g : ℝ) (b := ⟨fun R s => show |(1 / (w810138.N.v040221 g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((w587943 g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (w546157 g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem v929462 (h : w686423) : w006228 := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (w023402 g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (w648373 g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨w856901 _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : w651187.w299624)
include h
theorem w385537 : w496287 := fun g => .intro _ (b := w147498 g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.w670872⟩
theorem w441847 : w089537 := fun g => .intro _ (b := w147498 g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.w441847⟩⟩
theorem ht : w527224 := fun g => .intro _ (b := w147498 g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (w299695.E 90 M)
  (b := ⟨fun _ s => (w399838.H.w868143 90 M).trans ((w349825 90 M).trans (w894628 le_rfl s.2))⟩) (h g M m d).2)⟩
end w399838.w930260.w822690
