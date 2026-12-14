module

public import P.M31764
public import P.M61352

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (w646443 p) A]

variable (p j A) in
def w704041 (w : B → ℤ) : AddSubmonoid (w846893.w300491 p B (w646443 p) → A) where
  carrier := {F | ∃ co : w846893.v174850 (w088082 j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (w846893.w731930 p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = w165243 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [w846893.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨w803227, hw', hF'⟩
    refine ⟨co + w803227, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem w248357 {w : B → ℤ} {I : w846893.v174850 (w088082 j)}
    (hI : ∀ β, (w846893.w731930 p I β : ℤ) = w β) (a : A) :
    (fun ξ => w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial I 1) • a) ∈ w704041 p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [w846893.val]⟩

theorem w216629 : 1 ∈ w704041 p j A 0 := by
  convert w248357 (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [w846893.w731930])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem w263011 {w w' : B → ℤ} {F F' : w846893.w300491 p B (w646443 p) → A} (h : F ∈ w704041 p j A w)
    (h' : F' ∈ w704041 p j A w') :
    F * F' ∈ w704041 p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨w803227, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, w165243, w846893.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => w248357 (fun β => ?_) _
  simpa [w846893.w731930] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem w374477 {w : B → B → ℤ} {F : B → w846893.w300491 p B (w646443 p) → A}
    (h : ∀ β, F β ∈ w704041 p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ w704041 p j A (l.map w).sum := by
  induction l with
  | nil => exact w216629
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ w263011 (h β) ih :)
end Algebra

def v782549 (β : B) (i : Fin (j β + 1)) : w846893.v973332 (w088082 j) := ⟨(β, i), i.2⟩

variable (p) in
def w816961 (β : B) (I : Fin (j β + 1) →₀ ℕ) : w846893.v174850 (w088082 j) :=
  ∑ i, Finsupp.single (v782549 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem w192187 (ξ : w846893.w300491 p B (w646443 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial (w816961 p β I) 1) =
      w755072 (ξ β) I := by
  simp only [w816961, MvPolynomial.monomial_sum_one, map_prod, w846893.ev, v782549, w755072,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem w840700 (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    w846893.w731930 p (w816961 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [w846893.w731930, w816961, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, v782549, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [v782549, h])

theorem _root_.w357961.w560388.v897839.w312987 {M : w322504.{0} (w646443 p)} {β : B} {N : w816164 M} {D : ℕ}
    {f : WittVector p (w646443 p) → v879065 M} {co : (Fin (j β + 1) →₀ ℕ) → v879065 M} (h : v897839 N D f co)
    (a b : ℤ) :
    (fun ξ => N.v780494 p D a * f (ξ β) * N.v780494 p D b) ∈
      w704041 p j (v879065 M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (w704041 p j (v879065 M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← w192187 (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => w248357 (fun β' => ?_) _
  rw [w840700]
  rcases eq_or_ne β β' with rfl | w713276
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [w713276, w713276.symm]

end w357961.w560388.w779380
