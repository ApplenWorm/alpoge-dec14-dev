import P.M18539

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField w439130.w906888 w439130.w906888.w682013

namespace w705835

theorem w475398 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem w956460 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine w475398 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end w705835

open w705835 in
theorem w925628 : w705835 := by
  intro A k R H N z C π hP
  have w713276 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    w475398 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => w837720 _ (C.E.w858857 v), fun v => ?_, fun v w hvw e => w713276 hvw ?_,
    fun v => A.w420401 π (C.E.z v), C.E.R, fun v => A.w267651 π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    w956460 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (w637941 π.1) (π.1 : ℕ)]
    simp only [w837720, Matrix.map_apply, C.w858857, w353126.v272779] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end w439130.w906888.v602443.w514021
