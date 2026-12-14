module

public import P.M00329
public import P.M55625
import P.M62579

@[expose] public section

open Finset

namespace w357961.v816579.w261637

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def w578634 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem w056371 (π : Equiv.Perm V) :
    w356815 (w578634 π Y) (w372561 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine w356815.v121055 (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [w578634, w372561, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem w035038 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    w857491 n (w578634 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = w578634 π W x := by
  simp only [w857491, w578634, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem w630251 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v w573381 => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at w573381 ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem w623251 {O : w724855} (h : ¬ w219943 O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (w354342 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    w451035 O (w578634 π (Fin (2 ^ β))) (v601940 en (Fin (2 ^ 4))) := by
  refine w451035.w720757 w906639 w825363 fun F hF => ?_
  have hc := w339082 h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.v163401 (w056371 (Y := Fin (2 ^ β)) π).v163401 id
    have h2 := F.v163401 (w148143 (en := en) (Y := Fin (2 ^ 4))).v163401 id
    rw [F.w372561] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [w630251 π S, w354342 S]

end w357961.v816579.w261637
