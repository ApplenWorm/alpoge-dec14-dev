module
public import P.M28689

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w846084
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem w531450 {c c' : ℝ} (h : c ≤ c') (Q : v129527 K dep) : w652669 p c Q ≤ w652669 p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem w588131 {c : ℝ} {I : v174850 dep} (h : v957260 p 1 I ≤ c) (Q : v129527 K dep) : D p K I Q ∈ w652669 p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w097386 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w221478 (v : v973332 dep) (k : ℕ) : v957260 p 1 (Finsupp.single v k) = k * w269440 p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem w772659 {c : ℝ} (h : 0 ≤ c) (Q : v129527 K dep) : Q ∈ w652669 p c Q := by
  have h0 : D p K (0 : v174850 dep) Q ∈ w652669 p c Q := w588131 (by rw [w097386]; exact h) Q
  rwa [w379477] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem w166256 (a : v174850 dep) : 0 ≤ v957260 p 1 a := w073840 (fun _ => zero_le_one) a

theorem w842334 {I J L : v174850 dep} (h : w731930 p L = w731930 p I + w731930 p J) : v957260 p 1 L = v957260 p 1 I + v957260 p 1 J := by
  rw [w723958, w723958, w723958, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem w145738 (I J : v174850 dep) (Q : v129527 K dep) : D p K I (D p K J Q) ∈ w652669 p (v957260 p 1 J + v957260 p 1 I) Q := by
  rw [← Module.End.mul_apply, w934202, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (w588131 (by rw [w842334 hL, add_comm]) Q)

theorem w850731 {c : ℝ} {Q R : v129527 K dep} (h : R ∈ w652669 p c Q) (I : v174850 dep) :
    D p K I R ∈ w652669 p (c + v957260 p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, w513829, rfl⟩ := hx
    exact w531450 (by linarith) Q (w145738 I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, w079083]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (w531450 ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, w763942]
    linarith [w166256 (p := p) q.1]

theorem w144055 (I : v174850 dep) (k : ℕ) (Q : v129527 K dep) : (D p K I ^ k) Q ∈ w652669 p (k * v957260 p 1 I) Q := by
  induction k with
  | zero => simpa using w772659 le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact w850731 ih I

theorem w305326 (I : v174850 dep) (k : ℕ) {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w548977 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ w548977 p dep K 1 (γ - k * v957260 p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact w168005 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem w555270 {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ w548977 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← w423200.1 h a ha]
  exact w166256 a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w636129 (ω : ι → ℝ) (a : v174850 dep) (c : K) : monomial a c ∈ w548977 p dep K ω (v957260 p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section w582376
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : v129527 K dep →ₗ[K] v129527 K dep :=
  weightedHomogeneousComponent (fun v : v973332 dep => (1 : ι → ℝ) v.1.1 * w269440 p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem w986610 {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w548977 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : v973332 dep => (1 : ι → ℝ) v.1.1 * w269440 p v) Q γ :=
  fun a ha => w423200.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem w813507 {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w548977 p dep K 1 γ) : comp p dep K γ Q = Q :=
  (w986610 h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem w265560 {Q : v129527 K dep} {γ δ : ℝ} (h : Q ∈ w548977 p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (w986610 h).weightedHomogeneousComponent_ne δ hδ

theorem w495690 {c γ δ : ℝ} {Q R : v129527 K dep} (hQ : Q ∈ w548977 p dep K 1 γ) (h : R ∈ w652669 p c Q) (B : v129527 K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : v174850 dep, v957260 p 1 I ≤ c ∧ ∃ A ∈ w271546 p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := w168005 I hQ
      have hx := w256183 hD (w636129 1 a b)
      by_cases hδ : δ = γ - v957260 p 1 I + v957260 p 1 a
      · rw [← hδ] at hx
        rw [w813507 hx]
        refine Submodule.subset_span ⟨I, hI, _, w606670.2 fun a' ha' => ?_, rfl⟩
        linarith [w423200.1 (w636129 (p := p) 1 a b) a' ha', w555270 h0 hD]
      · rw [w265560 hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end w582376

end w357961.w560388.w846893.w846084
