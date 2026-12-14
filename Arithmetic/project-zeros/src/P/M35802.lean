module

public import P.M62985
public import P.M18295
public import P.M58709

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

namespace w842836

variable {A : v746865} {k : ℕ}

theorem w154907 (F : w831772 A k) (v : Fin k) : F.w739387 v ≠ 0 := by
  unfold w831772.w739387 w831772.w313477
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem w845461 (F : w831772 A k) : Function.Injective F.v139598.mulVec := by
  intro x y hxy
  funext w136914
  obtain ⟨Q, hQ⟩ := w572589 F w136914.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.w739387 w136914.2 ^ (2 * (2 * F.w669257)) ≠ 0 := pow_ne_zero _ (w154907 F w136914.2)
  have h2 := congrFun (smul_right_injective _ hc h) w136914.1
  simpa [Matrix.mulVec, dotProduct, w996693] using h2

theorem w599189 {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : w322504.w553964 U ≤ w322504.w553964 U' := by
  unfold w322504.w553964
  refine ENNReal.toReal_mono (w322504.w306537 _ _) ?_
  have h1 := w924590.w800780 _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.w961613] at h1

end w842836

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w610991 (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.w669257))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.w546686 ℓ F.v139598 (v747052.Sub.v361912 T) ≤ A.w546686 ℓ F.v139598 (v747052.Sub.v361912 T') +
      ENNReal.ofReal (F.w869371 ℓ v * (w322504.w553964 (T v) - w322504.w553964 (T' v))) := by
  obtain ⟨Q, hQ⟩ := w842836.w572589 F v
  have hd := w842836.w154907 F v
  have h := w842836.w801113 ℓ F.v139598 Q (pow_ne_zero (2 * (2 * F.w669257)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.w739387 v ^ (2 * (2 * F.w669257))) : ℝ) = F.w869371 ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.w739387 v ^ (2 * (2 * F.w669257))) = 2 * (2 * F.w669257) * padicValInt ℓ (F.w739387 v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold w831772.w869371
    push_cast
    ring
  rwa [he] at h

theorem w938286 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    {B : ℕ → w657597 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).w015542) :
    A.w546686 ℓ F.v139598 (F.w255194 b B) ≤
      A.w546686 ℓ F.v139598 F.S + ENNReal.ofReal (∑ v, F.w869371 ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.w669257)) := fun s w =>
    if w ∈ s then F.w758987 b B w ⊓ w022620 (F.E.z w) F.w669257 else F.w758987 b B w
  have he0 : ∀ v, 0 ≤ F.w869371 ℓ v := fun v => by
    unfold w831772.w869371
    positivity
  have w579870 : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (w842836.w599189 inf_le_left)
  have w424931 : ∀ s : Finset (Fin k), A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U ∅)) ≤
      A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.w869371 ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : w322504.w553964 (U s a) - w322504.w553964 (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.w610991 ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U ∅))
          ≤ A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.w869371 ℓ v * F.delta b B v) := ih
        _ ≤ A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U (insert a s))) + ENNReal.ofReal (F.w869371 ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.w869371 ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.w869371 ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (w579870 a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (w579870 v)), Finset.sum_insert ha]
  have h0 : v747052.Sub.v361912 (U ∅) = F.w255194 b B := by
    unfold w831772.w255194
    congr 1
  have hS : v747052.Sub.v361912 (U Finset.univ) ≤ F.S := v747052.Sub.v571246 fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U ∅))
      ≤ A.w546686 ℓ F.v139598 (v747052.Sub.v361912 (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.w869371 ℓ v * F.delta b B v) := w424931 Finset.univ
    _ ≤ A.w546686 ℓ F.v139598 F.S + ENNReal.ofReal (∑ v, F.w869371 ℓ v * F.delta b B v) :=
        add_le_add (w968108 ℓ (w842836.w845461 F) hS) le_rfl

end w831772

end w920300.w403676
