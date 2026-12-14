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
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [w755816 x (Q * R), w755816 x Q, w755816 x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem w063160 (hy : y.1.2 + 1 = dep y.1.1) (x u : v973332 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ w932892 K y := by
  refine supported_mono ?_ (w794605 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem w931861 (hy : y.1.2 + 1 = dep y.1.1) (x : v973332 dep) {a : v129527 K dep} (ha : a ∈ w932892 K y) :
    D p K (Finsupp.single x 1) a ∈ w932892 K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact w063160 hy x u
  | algebraMap c =>
    rw [w755816]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [w240751]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem w140227 (hy : y.1.2 + 1 = dep y.1.1) (Q : v129527 K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [w755816, Finset.sum_eq_single y, (w794605 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(w794605 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (v129527 K dep)) : Polynomial (w932892 K y) →+ Polynomial (w932892 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem v722547 (E : Module.End K (v129527 K dep)) (f : Polynomial (w932892 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem w656520 (E : Module.End K (v129527 K dep)) (i : ℕ) (Q : v129527 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, v722547, w027261, pow_succ', Module.End.mul_apply]

theorem w156745 (hy : y.1.2 + 1 = dep y.1.1) (x : v973332 dep) : w279396 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [v722547, v722547, v722547, map_mul, w240751, map_add, map_mul, map_mul, w619835, w619835]
  const a := ⟨⟨_, w931861 hy x a.2⟩, by rw [v722547, w540656]; exact w432244 ⟨_, w931861 hy x a.2⟩⟩
  var := ⟨⟨_, w063160 hy x y⟩, by rw [v722547, w283183]; exact w432244 ⟨_, w063160 hy x y⟩⟩

theorem w627884 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K dep} (h : Q ∈ w548977 p dep K ω γ) (I : v174850 dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ w548977 p dep K ω (γ - i * v957260 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact w168005 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem w857396 (hy : y.1.2 + 1 = dep y.1.1) : w269440 p y = 1 := by
  rw [w269440, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem w148246 {ω : ι → ℝ} {I J : v174850 dep} {k : ℕ} (h : w731930 p J = k • w731930 p I) :
    v957260 p ω J = k * v957260 p ω I := by
  rw [w723958, w723958, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem w796004 (I : v174850 dep) (i : ℕ) {c : ℝ} (h : i * v957260 p 1 I ≤ c) (Q : v129527 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : v174850 dep, v957260 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := w402816 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, w513829, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (w148246 w513829).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE w745764 => exact add_mem hE w745764
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem v263823 [CharP K p] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : v973332 dep, w269440 p x * p = 1 ∧ ∀ Q : v129527 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [w482457 l j 1 hj]
    exact w140227 hy Q

end w357961.w560388.w846893.w425627
