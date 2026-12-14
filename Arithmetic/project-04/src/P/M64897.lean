module
public import P.M62172
public import P.M19226

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w425627
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev w932892 (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem w301686 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ w932892 K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (w932892 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, w301686 h⟩

variable (K) in
def ε (y : σ) : Polynomial (w932892 K y) →ₐ[w932892 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem w229663 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem w727853 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, w301686 h⟩ := by simp [θ, h]

theorem w432244 (a : w932892 K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact w727853 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem w283183 : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem w540656 (a : w932892 K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem w027261 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (w432244 (algebraMap K (w932892 K y) c))).trans (w540656 _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, w229663, w283183]
    · rw [w727853 h, w540656]

theorem w619835 (f : Polynomial (w932892 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, w540656, w283183, w432244, w229663]

theorem w657986 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (w932892 K y) c) := w432244 (algebraMap K (w932892 K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, w229663, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [w727853 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem w320522 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ w932892 K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (w301686 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem w281451 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, w320522 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, w229663, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact w432244 ⟨_, w320522 a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem w221478 (v : v973332 dep) (k : ℕ) : v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem w636129 {a : v174850 dep} {γ : ℝ} (h : v957260 p ω a = γ) (c : K) : monomial a c ∈ w548977 p dep K ω γ := by
  classical
  refine w423200.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem w351428 {κ : Type} (s : Finset κ) {f : κ → v129527 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ w548977 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ w548977 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w636129 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w256183 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem w044107 {n : ℕ} {M : Matrix (Fin n) (Fin n) (v129527 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ w548977 p dep K ω (r i - c k)) : M.det ∈ w548977 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (w351428 _ fun i _ => h (s i) i) _

theorem w041302 {y : v973332 dep} {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w548977 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : v129527 K dep) ∈ w548977 p dep K ω (γ - k * (ω y.1.1 * w269440 p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [w281451, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine w636129 ?_ _
    rw [← w423200.1 h a ha, ← hk, ← w221478, eq_sub_iff_add_eq, ← w763942, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end w357961.w560388.w846893.w425627
