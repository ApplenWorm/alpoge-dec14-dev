module

public import P.M22201
public import P.M44361

@[expose] public section

open Finset Polynomial

namespace w357961.w266676

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

noncomputable def w888415 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def v957260 (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem w704082 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (w888415 A T x).natDegree ≤ v957260 A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans <|
    (natDegree_prod_le _ _).trans <| sum_le_sum fun v _ => ?_
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem w216341 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (w888415 A T x).eval t = w488702 (fun v a b => (A v a b).eval t) T x := by
  simp [w888415, w488702, eval_finsetSum, eval_prod]

theorem w177059 {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i => X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ => hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  exact prod_congr rfl fun i _ => by rw [hq i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

omit [∀ v, Fintype (X v)] in
theorem w476166 (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    w488702 (fun v a b => (if v = o then c else 1) * B v a b) T x = c * w488702 B T x := by
  simp only [w488702, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

theorem w799113 {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : w119258 A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    w857491 n S x = ∑ j : Fin (v957260 A * n + 1), (w891608 j).coeff (e * n) *
      w488702 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (v272779 j))
        (w857491 n T) x := by
  set P : ℚ[X] := ∏ i, w888415 A T fun v => x v i with hP
  have w795580 : P.natDegree < v957260 A * n + 1 := Nat.lt_succ_of_le <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun i _ => w704082 A T _).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = w857491 n S x := by
    rw [hP, w177059]
    · exact prod_congr rfl fun i _ => by simpa [w888415] using h (fun v => x v i) e le_rfl
    · intro i d hd
      simpa [w888415, hd.ne] using h (fun v => x v i) d hd.le
  rw [← hc, w828886 P w795580]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [hP, eval_prod]
  simp only [w216341]
  exact congrFun (w967469 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (v272779 j)) fun _ => T) x

end w357961.w266676
