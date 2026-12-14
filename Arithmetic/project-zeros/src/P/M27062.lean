module
public import P.M28492

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w755553
variable {K : Type} [Field K]

abbrev w455305 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev w317477 (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem w139101 (c : K) : w455305 (X - C c) = w317477 c := by simp [w455305, w317477]
theorem w696953 {p : K[X]} (h : p ≠ 0) : w455305 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem w180051 (c : K) : w317477 c ≠ 0 := w139101 c ▸ w696953 (X_sub_C_ne_zero c)
theorem w500665 (r : RatFunc K) : w455305 r.denom * r = w455305 r.num := by
  rw [mul_comm, ← (div_eq_iff (w696953 r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem w210049 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : w419391 (c : OnePoint K) (w455305 p / w455305 q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem w567263 {r : RatFunc K} : w419391 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem w287794 {s : OnePoint K} {r r' : RatFunc K} (h : w419391 s r) (h' : w419391 s r') : w419391 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem w735503 {s : OnePoint K} {r r' : RatFunc K} (h : w419391 s r) (h' : w419391 s r') : w419391 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem w823630 (s : OnePoint K) (a : K) : w419391 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def v129527 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | w419391 s r}
  mul_mem' := w287794
  add_mem' := w735503
  algebraMap_mem' := w823630 s

theorem w228450 {s : OnePoint K} {r : RatFunc K} : r ∈ v129527 s ↔ w419391 s r := Iff.rfl
theorem w947661 (c : K) (p : K[X]) : w455305 p ∈ v129527 (c : OnePoint K) :=
  show (w455305 p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem w575442 (c c' : K) : w317477 c' ∈ v129527 (c : OnePoint K) := w139101 c' ▸ w947661 c _
theorem v863220 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : w455305 p / w455305 q ∈ v129527 (c : OnePoint K) := w210049 p hq
theorem v400669 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (w455305 q)⁻¹ ∈ v129527 (c : OnePoint K) := by simpa using v863220 1 hq
theorem w002398 (c : K) {a : ℤ} (ha : 0 ≤ a) : w317477 c ^ a ∈ v129527 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (w575442 c c) a

theorem w902465 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem w590698 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (w455305 p / w455305 q) ∈ v129527 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [w228450]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (w696953 hp) (w696953 hq)),
    w902465, RatFunc.intDegree_div (w696953 hp) (w696953 hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem w614461 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (w455305 p / w455305 q) ∈ v129527 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (w590698 a hp hq).2 h
theorem w780337 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ v129527 (OnePoint.infty : OnePoint K) :=
  w228450.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [w902465]; exact ha)

theorem w928797 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ v129527 (c : OnePoint K))
    (h : w455305 p = w317477 c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := w228450.1 hr
  have key : w455305 (p * r.denom) = w455305 ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, w139101, h, ← w500665]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem w479895 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section w739280
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def w119898 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem w491018 : (w119898 b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem w435104 : w119898 b n ≠ 0 := (w491018 b n).ne_zero
theorem w098014 : (w119898 b n).natDegree = ∑ v, n v := by
  rw [w119898, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem w400947 {s : K} (hs : ∀ v, s ≠ b v) : (w119898 b n).eval s ≠ 0 := by
  rw [w119898, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem w317444 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ w119898 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end w739280

end w357961.w080701.w755553
