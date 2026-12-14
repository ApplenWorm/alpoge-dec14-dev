module
public import P.M29515

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w846084
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem w247745 : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem w633687 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [w247745] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

theorem w046989 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl

omit [Fact p.Prime] in
theorem w885402 [CharP K p] (h : pderiv y Q = 0) {a : σ →₀ ℕ} (ha : a ∈ Q.support) : p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · rw [h0]; exact dvd_zero p
  have hle : Finsupp.single y 1 ≤ a := Finsupp.single_le_iff.2 h0
  have hc := coeff_pderiv (i := y) Q (a - Finsupp.single y 1)
  rw [h, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hc
  exact (CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc.symm).resolve_left (mem_support_iff.1 ha))
end supported

variable {y : v973332 dep} {Q : v129527 K dep}

theorem w961539 (hy : y.1.2 + 1 = dep y.1.1) (v : v973332 dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [w755816]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (w633687 h u)
  refine supported_mono ?_ (w794605 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

theorem w649738 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [w755816]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, w046989 h, mul_zero]
  · rw [(w794605 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem w197727 [CharP K p] [Infinite K] (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩ : v973332 dep) 1) ^ p ^ i = D p K (Finsupp.single (⟨(l, i), hi⟩ : v973332 dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), w482457 l i 1 hi]

theorem w248697 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩

theorem w612176 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ w548977 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : v129527 K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ w548977 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ w652669 p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : v973332 dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : v174850 dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : v973332 dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, w197727 y.1.1 h0 y.1.2 y.2]
    exact w649738 hy hs
  obtain ⟨i, hi, w713276, hz⟩ := w248697 hQ htop
  have w795580 : v957260 p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (w221478 _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * v957260 p 1 I ≤ 1 := by
    rw [w795580, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * v957260 p 1 I, w713276, w305326 I i hγ, ?_, w531450 hi1 Q (w144055 I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (w166256 I))
  · clear hi w713276 hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact w961539 hy _ ih
  · refine w279293 (p := p) fun v w573381 => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := w573381
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← w197727 y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end w357961.w560388.w846893.w846084
