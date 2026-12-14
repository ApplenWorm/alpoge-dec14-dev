module

public import P.M28492

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w755553
variable {K : Type} [Field K]

abbrev w455305 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev w317477 (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem w139101 (c : K) : w455305 (X - C c) = w317477 c := by simp
theorem w696953 {p : K[X]} (h : p ≠ 0) : w455305 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem w180051 (c : K) : w317477 c ≠ 0 := w139101 c ▸ w696953 (X_sub_C_ne_zero c)
theorem w500665 (r : RatFunc K) : w455305 r.denom * r = w455305 r.num := by
  have h := w696953 r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem w210049 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : w419391 (c : OnePoint K) (w455305 p / w455305 q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem w567263 {r : RatFunc K} : w419391 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem w287794 {s : OnePoint K} {r r' : RatFunc K} (h : w419391 s r) (h' : w419391 s r') : w419391 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [w567263] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem w735503 {s : OnePoint K} {r r' : RatFunc K} (h : w419391 s r) (h' : w419391 s r') : w419391 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [w567263] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem w823630 (s : OnePoint K) (a : K) : w419391 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [w567263]
  | coe c => simp [w419391]

def v129527 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | w419391 s r}
  mul_mem' := w287794
  add_mem' := w735503
  algebraMap_mem' := w823630 s

theorem w228450 {s : OnePoint K} {r : RatFunc K} : r ∈ v129527 s ↔ w419391 s r := Iff.rfl
theorem w947661 (c : K) (p : K[X]) : w455305 p ∈ v129527 (c : OnePoint K) := by simp [w228450, w419391]
theorem w575442 (c c' : K) : w317477 c' ∈ v129527 (c : OnePoint K) := w139101 c' ▸ w947661 c _
theorem v863220 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : w455305 p / w455305 q ∈ v129527 (c : OnePoint K) :=
  w210049 p hq
theorem v400669 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (w455305 q)⁻¹ ∈ v129527 (c : OnePoint K) := by
  simpa using v863220 1 hq
theorem w002398 (c : K) {a : ℤ} (ha : 0 ≤ a) : w317477 c ^ a ∈ v129527 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (w575442 c c) a

theorem w902465 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem w590698 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (w455305 p / w455305 q) ∈ v129527 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [w228450, w567263, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (w696953 hp) (w696953 hq)), RatFunc.intDegree_div (w696953 hp) (w696953 hq),
    w902465, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem w614461 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (w455305 p / w455305 q) ∈ v129527 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (w590698 a hp hq).2 h
theorem w780337 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ v129527 (OnePoint.infty : OnePoint K) := by
  rwa [w228450, w567263, w902465]

theorem w928797 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ v129527 (c : OnePoint K))
    (h : w455305 p = w317477 c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, w139101, h, ← w500665 r]
  ring

theorem w479895 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section w739280
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def w119898 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem w491018 : (w119898 b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem w435104 : w119898 b n ≠ 0 := (w491018 b n).ne_zero
theorem w098014 : (w119898 b n).natDegree = ∑ v, n v := by
  rw [w119898, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem w400947 {s : K} (hs : ∀ v, s ≠ b v) : (w119898 b n).eval s ≠ 0 := by
  rw [w119898, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem w317444 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ w119898 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end w739280

end w357961.w080701.w755553
