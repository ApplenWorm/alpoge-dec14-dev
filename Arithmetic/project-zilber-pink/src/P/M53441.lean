module
public import P.M64897

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w425627
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : v973332 dep}

theorem w240751 (x : v973332 dep) (Q R : v129527 K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [w755816 x (Q * R), w755816 x Q, w755816 x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem w063160 (hy : y.1.2 + 1 = dep y.1.1) (x u : v973332 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ w932892 K y := by
  refine supported_mono ?_ (w794605 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem w931861 (hy : y.1.2 + 1 = dep y.1.1) (x : v973332 dep) {a : v129527 K dep}
    (ha : a ∈ w932892 K y) : D p K (Finsupp.single x 1) a ∈ w932892 K y := by
  have h1 := w240751 (p := p) x (1 : v129527 K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact w063160 hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [w240751]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem w140227 (hy : y.1.2 + 1 = dep y.1.1) (Q : v129527 K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [w755816, Fintype.sum_eq_single y, (w794605 y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((w794605 y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (v129527 K dep)) : Polynomial (w932892 K y) →+ Polynomial (w932892 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem v722547 (E : Module.End K (v129527 K dep)) (f : Polynomial (w932892 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem w656520 (E : Module.End K (v129527 K dep)) (i : ℕ) (Q : v129527 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [v722547, w027261]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem w156745 (hy : y.1.2 + 1 = dep y.1.1) (x : v973332 dep) :
    w279396 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [v722547, map_mul, w240751, map_add, w619835]
  const a := ⟨⟨_, w931861 hy x a.2⟩, by rw [v722547, w540656]; exact w432244 ⟨_, _⟩⟩
  var := ⟨⟨_, w063160 hy x y⟩, by rw [v722547, w283183]; exact w432244 ⟨_, _⟩⟩

theorem w627884 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K dep} (h : Q ∈ w548977 p dep K ω γ) (I : v174850 dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ w548977 p dep K ω (γ - i * v957260 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * v957260 p ω I = γ - i * v957260 p ω I - v957260 p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact w168005 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem w857396 (hy : y.1.2 + 1 = dep y.1.1) : w269440 p y = 1 := by
  rw [w269440, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem w148246 {ω : ι → ℝ} {I J : v174850 dep} {k : ℕ} (h : w731930 p J = k • w731930 p I) :
    v957260 p ω J = k * v957260 p ω I := by
  rw [w723958, w723958, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem w796004 (I : v174850 dep) (i : ℕ) {c : ℝ} (h : i * v957260 p 1 I ≤ c) (Q : v129527 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : v174850 dep, v957260 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : v174850 dep, w731930 p J = i • w731930 p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : v174850 dep, v957260 p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, w513829, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (w148246 w513829).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (w402816 (p := p) (K := K) I i)

theorem v263823 [CharP K p] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : v973332 dep, w269440 p x * p = 1 ∧
      ∀ Q : v129527 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← w857396 (p := p) hy]
    simp only [w269440, div_mul_eq_mul_div, ← pow_succ]
  · rw [w482457 l j 1 hj]
    exact w140227 hy Q

end w357961.w560388.w846893.w425627
