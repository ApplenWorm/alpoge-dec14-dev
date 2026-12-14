import P.M87236
import P.M89270
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w409063 w093127 w039537)
open w964983 (w379299 v376252 w731612 v930430)
open w964983.P (w350410)
open Z.w384949 (w818455)
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : w295602 D.n ℝ} {q : ℚ} {l : w427199 D.n ℚ} {γ : w473129 D.n} {γ' : w473129 H.n}
theorem w223708 (cn : w731612) (k : w738794) (w857745 : w260610) : w594621 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z w807418 _ i w446746 s t => ?_⟩
  have h := w850773 s t
  have q0 := Rat.num_pos.2 (w261572 s t)
  have w085426 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, w780697, w991243⟩ := w101469 h cn k
  refine ⟨fun f => ⟨up k s i w446746, fun ⟨F, a, b⟩ => (h.w499379 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := w964983.P.w902096 H) u1 _, w964983.P.w887782 (pow_mem (S := w964983.P.w902096 H) w780697 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (v376252 H y), ← h.w744003.v376252 cn rfl w085426 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (w991243 y m).2.1]
    rfl
  have a := w818455 (((w229411 D 3).1 γ).1 g).1
  have b := w057925 s g e f m
  have c := (w991243 y m).2.2 _ (v089970 γ' y) (Z.w384949.w731153 a.1) (w678249 b.1 y ▸ Z.w384949.w104969 a (h.mem y m))
  have d := w532367 (D := w964983.P.w744003 (h.mem _ w350410)) h.w744003 cn rfl w085426 (w264008 _ g)
    (v105279 w857745 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (w057925 s g e f m).2) b.1 w807418 m
  rw [w636683, w636683, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end w581521.w569026.w544176
