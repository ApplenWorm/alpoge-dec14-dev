module

public import P.M00329
public import P.M55625
import P.M62579

@[expose] public section

open Finset

namespace w357961.v816579.w261637

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def w578634 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem w056371 (π : Equiv.Perm V) :
    w356815 (w578634 π Y) (w372561 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine w356815.v121055 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, w372561, ite_zero_mul_ite_zero, mul_one, w578634]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases w573381 : π v = v
  · simp [w573381]
  · simp [w573381, Ne.symm w573381]

omit [DecidableEq V] [Fintype Y] in
theorem w035038 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : w857491 n (w578634 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = w578634 π W x := by
  rw [w857491, w578634]
  simp only [w578634, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem w630251 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v w573381 => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at w573381 ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem w623251 {O : w724855} (h : ¬ w219943 O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (w354342 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    w451035 O (w578634 π (Fin (2 ^ β))) (v601940 en (Fin (2 ^ 4))) := by
  refine w451035.w720757 w906639 w825363 fun F hF => ?_
  refine (F.v163401 (w056371 π).v163401 id).trans (le_trans ?_ (F.v163401 w148143.v163401 id))
  have key := w339082 h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have w463900 : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.w372561, w463900, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (w630251 π S)
    have h2 := w354342 S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end w357961.v816579.w261637
