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
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (w932892 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, w301686 h⟩

variable (K) in
def ε (y : σ) : Polynomial (w932892 K y) →ₐ[w932892 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem w229663 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem w727853 {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, w301686 h⟩ := by simp [θ, h]

theorem w432244 (a : w932892 K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] w932892 K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, w727853 u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem w283183 : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem w540656 (a : w932892 K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem w027261 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) w229663).trans w283183
  · exact (congrArg (ε K y) (w727853 h)).trans (w540656 _)

theorem w619835 (f : Polynomial (w932892 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [w540656, w432244]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, w283183, w229663]

theorem w657986 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, w229663]; ring
    · simp [hP, Polynomial.derivative_mul, w727853 h, pderiv_X_of_ne h, mul_comm]

theorem w320522 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ w932892 K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem w281451 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, w320522 a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (w619835 _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem w221478 (v : v973332 dep) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem w636129 {a : v174850 dep} {γ : ℝ} (h : v957260 p ω a = γ) (c : K) :
    monomial a c ∈ w548977 p dep K ω γ := by
  classical
  exact w423200.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem w351428 {κ : Type} (s : Finset κ) {f : κ → v129527 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ w548977 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ w548977 p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact w636129 (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact w256183 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem w044107 {n : ℕ} {M : Matrix (Fin n) (Fin n) (v129527 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ w548977 p dep K ω (r i - c k)) : M.det ∈ w548977 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := w351428 Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem w041302 {y : v973332 dep} {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w548977 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : v129527 K dep) ∈ w548977 p dep K ω (γ - k * (ω y.1.1 * w269440 p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [w281451, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine w636129 ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← w221478, ← w763942, Finsupp.erase_add_single]
    exact w423200.1 h a ha
  · exact zero_mem _
end degree

end w357961.w560388.w846893.w425627
