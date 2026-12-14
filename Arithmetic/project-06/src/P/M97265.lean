module
public import P.M39842
import P.M48751

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)

private def w103423 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def w522528 {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (w103423 N m) (P.coeff m)

private theorem w597459 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    w103423 N m none = N - m none := by
  classical
  simp [w103423, Finsupp.update_apply]

private theorem w522278 {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : w103423 N m = w103423 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [w597459] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [w103423, Finsupp.update_apply] using this

private theorem w332741 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((w103423 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [w597459]
  simp only [w103423, Finsupp.some_update_none]
  omega

private theorem w270073 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((w103423 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [w597459]
  simp only [w103423, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem w859574 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (w522528 N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [w522528, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    w270073 f hf y m ((w439130.w966260.w930355.w161731.w663916 P hm none).trans hP)]

private theorem w906168 {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (w522528 N P).coeff (w103423 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (w439130.w966260.w930355.w161731.w663916 P hm' none).trans hP
  rw [w522528, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' w713276
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => w713276 (w522278 (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem w745865 {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : w522528 N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := w906168 P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem w487126 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := w366709 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem w126964 {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : v721114 X (size L) P) : v721114 X (size (L + 1)) (w522528 (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((w332741 _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := w487126 L
    omega
  · refine (w439130.w966260.w930355.w161731.w856059 _ _).trans ?_
    simp only [w439130.w966260.w930355.w161731.w289370]
    exact hP.2.trans (Nat.pow_le_pow_right hX (w666759 (Nat.le_succ L)))

theorem w912248 : w763675 := by
  intro F _ 𝒢 X L f hX hf w107972
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      w920146 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (w325991 _).ne') (w102877 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (w107972 h0), w522528 (size L) P, w745865 hPs.1 hP0,
      w126964 hX hPs, ?_⟩
    have := w859574 f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end w439130.V.w121505
