module
public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w538738

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w282860 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w285005 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ w271546 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ w271546 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (p := p) (ω := ω) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w294710 (w539713 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem w261534 {n m : ℕ} (v : v973332 (w158898 n (m + 1))) : w269440 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w269440]
  simp only [w158898]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem w166392 {n m : ℕ} (a : v174850 (w158898 n (m + 1))) :
    v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, w261534]

end w538738

open w538738 in
theorem w751511 : w538738 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (w282860 ?_ (w285005 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * v957260 p 1 a := by
        rw [w166392, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hΛ

end w439130.w000119.w851393
