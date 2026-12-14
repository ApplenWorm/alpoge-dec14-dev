import Mathlib
import P.M36900
set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def w960018 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem w294516 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    w960018 τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem w459273 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ w960018 τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem w182434 (τ : ℂ ≃+* ℂ) : w960018 τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [w960018]

theorem w935307 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : w960018 τ (p + q) ≤ w960018 τ p + w960018 τ q := by
  rw [w294516 τ (p + q) _ MvPolynomial.support_add, w294516 τ p _ Finset.subset_union_left,
    w294516 τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem w464144 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : w960018 τ (-p) = w960018 τ p := by
  simp [w960018, MvPolynomial.support_neg]

theorem w738744 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : w960018 τ (p - q) ≤ w960018 τ p + w960018 τ q := by
  rw [sub_eq_add_neg, ← w464144 τ q]; exact w935307 τ p (-q)

theorem w869564 {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    w960018 τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w960018 τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w182434]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w935307 τ _ _).trans (add_le_add le_rfl ih)

theorem w082925 (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : w960018 τ (c • p) ≤ ‖τ c‖ * w960018 τ p := by
  rw [w294516 τ (c • p) p.support MvPolynomial.support_smul, w960018, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem w297410 (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : w960018 τ (n • p) ≤ n * w960018 τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (w082925 τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem w130160 (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : w960018 τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [w294516 τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem w155672 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : w960018 τ (p * q) ≤ w960018 τ p * w960018 τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : w960018 τ p * w960018 τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold w960018; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (w869564 τ _ _).trans (Finset.sum_le_sum fun α _ => (w869564 τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (w130160 τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem w901592 (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem w379474 (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    w960018 τ (pderiv i p) ≤ D * w960018 τ p := by
  have e : (D : ℝ) * w960018 τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold w960018; rw [Finset.mul_sum]
  rw [w901592, e]
  refine (w869564 τ _ _).trans (Finset.sum_le_sum fun α hα => (w130160 τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def w073101 (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem w769519 (t N : ℕ) : w073101 (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem w154548 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : w073101 p t N) (hq : w073101 q t N) :
    w073101 (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem w873515 {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : w073101 p t N) : w073101 (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem w412600 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : w073101 p t N) (hq : w073101 q t N) :
    w073101 (p - q) t N := by
  rw [sub_eq_add_neg]; exact w154548 hp (w873515 hq)

theorem w455530 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, w073101 (f j) t N) :
    w073101 (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w769519 (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w154548 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w368650 (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : w073101 p t N) : w073101 (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem w580703 {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : w073101 p t₁ N₁) (hq : w073101 q t₂ N₂) :
    w073101 (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem w898698 {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : w073101 p t N) (h : ∀ s, s + t = N → s + t' = N') :
    w073101 p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem w108940 (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, w901592, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at w713276
  split_ifs at w713276 with he
  · have h1 : α i ≠ 0 := by intro h0; apply w713276; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl w713276

theorem w926463 (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : w073101 p t N) : w073101 (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (w108940 i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem w404691 (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : w073101 p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def w091178 (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem w763822 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : w091178 S p) (hq : w091178 S q) : w091178 S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem w472558 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : w091178 S p) (hq : w091178 S q) : w091178 S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem w289929 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : w091178 S p) (hq : w091178 S q) : w091178 S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem w397879 {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, w091178 S (f j)) :
    w091178 S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem w580302 {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : w091178 S p) : w091178 S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem w866187 {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : w091178 S p) : w091178 S (pderiv i p) :=
  fun μ => by
  rw [w901592, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem w290160 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem w632337 [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem w956673 [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : w073101 p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ w960018 τ p * ‖χ ∘ x‖ ^ N := by
  have e : w960018 τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold w960018; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact w632337 (χ ∘ x) μ

theorem w141401 [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem w774512 [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [w141401] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨w141401 l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem w594567 [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : w073101 p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have w494011 : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have w149773 : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left w494011, min_eq_left w149773] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem w719796 (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (w618006 : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w618006 (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem w540047 (e d : ℕ) (Y w751243 : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (w671926 : 0 ≤ w751243) (hA : w751243 ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (w751243 * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have w594193 : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have w238992 : (2 : ℝ) ≤ E := by linarith
  have w076856 : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have w325243 : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) w238992 e)
  have w547309 : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (w751243 * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : w751243 * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) w076856
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (w751243 * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 w547309
      _ = 2 * Y ^ (e + 2) * E := by ring
  have w439650 : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have w745081 : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) w594193 _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (w751243 * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB w325243 (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) w076856
        exact mul_le_mul_of_nonneg_right (mul_le_mul w238992 w439650 (by positivity) w076856) w076856
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr w745081

theorem w148710 (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem w378320 {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, w960018 τ q ≤ M := by
  choose B hB0 hB using fun μ => w148710 (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold w960018; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def w159011 (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def w822465 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def w392151 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => w822465 𝔇 Q i l.length (w392151 𝔇 Q P₀ l)

def w259806 (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, w960018 τ (P b)

theorem w438404 (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = w159011 x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    w159011 x φ (w822465 𝔇 Q i n P) = δ i (w159011 x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * w159011 x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := w290160 x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (w159011 x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (w159011 x φ P) = ∑ b, (aeval x (P b) * w159011 x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold w159011
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold w159011
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * w159011 x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold w159011
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold w159011 w822465
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem w335090 (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = w159011 x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    w159011 x φ (w392151 𝔇 Q P₀ l) = w247045 x δ 𝔇 l (w159011 x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [w392151, w438404 x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [w247045, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem w286204 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (w088994 : w073101 𝔇 0 (d + 1)) (w261472 : ∀ i a b, w073101 (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, w073101 (P b) (κ b) N) (b : Fin m) :
    w073101 (w822465 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold w822465
  refine w412600 (w154548 ?_ ?_) ?_
  · exact w898698 (w580703 (w926463 i (hP b)) w088994) (fun s hs => by omega)
  · exact w455530 _ _ fun a _ => w898698 (w580703 (hP a) (w261472 i a b)) (fun s hs => by omega)
  · exact w368650 n (w898698 (w580703 (w926463 i w088994) (hP b)) (fun s hs => by omega))

theorem w789270 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (w088994 : w073101 𝔇 0 (d + 1)) (w261472 : ∀ i a b, w073101 (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, w073101 (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    w073101 (w392151 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [w392151] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact w286204 𝔇 Q κ d w088994 w261472 i _ _ _ ih b

theorem w741209 (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (w088994 : w091178 S 𝔇) (hQ : ∀ i a b, w091178 S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, w091178 S (P₀ b)) (l : List σ) (b : Fin m) : w091178 S (w392151 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact w472558 (w763822 (w289929 (w866187 i (ih b)) w088994)
      (w397879 _ _ fun a _ => w289929 (ih a) (hQ i a b))) (w580302 _ (w289929 (w866187 i w088994) (ih b)))

theorem w079697 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (w088994 : w073101 𝔇 0 (d + 1)) (hA : w960018 τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, w960018 τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, w073101 (P b) (κ b) N) :
    w259806 τ (w822465 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * w259806 τ P := by
  have w795580 : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have w050239 : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := w088994 μ hμ; omega
  have w671926 : 0 ≤ A := (w459273 τ 𝔇).trans hA
  have hpd : w960018 τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (w379474 τ i 𝔇 (d + 1) w050239).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, w960018 τ (w822465 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * w960018 τ (P b) + ∑ a, w960018 τ (P a) * w960018 τ (Q i a b) := by
    intro b
    unfold w822465
    have t1 : w960018 τ (pderiv i (P b) * 𝔇) ≤ N * w960018 τ (P b) * A :=
      (w155672 τ _ _).trans (mul_le_mul (w379474 τ i (P b) N (w795580 b)) hA (w459273 τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (w459273 τ _)))
    have t2 : w960018 τ (∑ a, P a * Q i a b) ≤ ∑ a, w960018 τ (P a) * w960018 τ (Q i a b) :=
      (w869564 τ _ _).trans (Finset.sum_le_sum fun a _ => w155672 τ _ _)
    have w823203 : w960018 τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * w960018 τ (P b)) :=
      (w297410 τ n _).trans (mul_le_mul_of_nonneg_left ((w155672 τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (w459273 τ _))) (Nat.cast_nonneg n))
    have w748634 := w738744 τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have w874698 := w935307 τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * w960018 τ (P b) * A + ∑ a, w960018 τ (P a) * w960018 τ (Q i a b) + n * ((d + 1) * A * w960018 τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold w259806
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, w960018 τ (P a) * w960018 τ (Q i a b) ≤ L * ∑ a, w960018 τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (w459273 τ _)
  nlinarith [this]

theorem w719293 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (w088994 : w073101 𝔇 0 (d + 1)) (w261472 : ∀ i a b, w073101 (Q i a b) (κ b) (κ a + d))
    (hA : w960018 τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, w960018 τ (Q i a b) ≤ L) (w262360 : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, w073101 (P₀ b) (κ b) k) (l : List σ) :
    w259806 τ (w392151 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * w259806 τ P₀ := by
  have w671926 : 0 ≤ A := (w459273 τ 𝔇).trans hA
  have w814361 : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [w392151]
  | cons i l ih =>
    have hs := w079697 τ 𝔇 Q κ d A L w088994 hA i (hL i) l.length (k + l.length * d) (w392151 𝔇 Q P₀ l)
      (w789270 𝔇 Q κ d w088994 w261472 k P₀ h0 l)
    have w143865 : 0 ≤ w259806 τ (w392151 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => w459273 τ _
    have hr0 : 0 ≤ w259806 τ P₀ := Finset.sum_nonneg fun _ _ => w459273 τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have w462571 : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) w814361) _
    simp only [w392151, List.length_cons]
    push_cast
    calc w259806 τ (w822465 𝔇 Q i l.length (w392151 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * w259806 τ (w392151 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * w259806 τ P₀) :=
          mul_le_mul hf ih w143865 (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * w259806 τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w462571 hr0) (by positivity)
      _ = _ := by ring

theorem w201147 (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem w636517 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, w073101 (P b) (κ b) N) (hS : ∀ b, w091178 S (P b)) :
    w892023 x φ κ K N (w159011 x φ P) := by
  unfold w892023 w159011
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, w201147 x μ _ _⟩

theorem w320520 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : w892023 x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = w159011 x φ P ∧ (∀ b, w073101 (P b) (κ b) N) ∧ ∀ b, w091178 S (P b) := by
  unfold w892023 at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold w159011
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (w201147 x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact w769519 _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [w159011], fun b => w769519 _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu w573381 =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, w934190, w298825⟩ := w573381
    refine ⟨P + P', ?_, fun b => w154548 (hP1 b) (w934190 b), fun b => w763822 (hP2 b) (w298825 b)⟩
    simp only [w159011, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem w348733 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, w073101 (P b) (κ b) N) :
    ‖χ (w159011 x φ P)‖ ≤ Real.exp C₀ * w259806 τ P * ‖χ ∘ x‖ ^ N := by
  unfold w159011 w259806
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (w960018 τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (w956673 x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem w022766 : w513712 := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ w387121 hY
  obtain ⟨-, -, -, w197245, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (w197245 i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (w197245 i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = w159011 x φ P ∧
      (∀ b, w073101 (P b) (κ b) (κ a + d)) ∧ ∀ b, w091178 v005914 (P b) :=
    fun i a => w320520 x φ κ v005914 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ w261472 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M w646646 hM using fun i a b => w378320 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have w262360 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => w646646 i a b
  have hL : ∀ τ i a, ∑ b, w960018 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => w646646 i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => w646646 i' a' b) (Finset.mem_univ i)))
  have w835882 : w073101 𝔇 0 (d + 1) := w404691 𝔇 (d + 1) hh
  have w985211 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, w960018 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold w960018
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (w387121 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have w539986 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := w594567 𝔇 (d + 1) w835882
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have w430589 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (w387121 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => w430589 z hz
  let w305071 : Subring ℂ := K.toSubalgebra.toSubring
  have w898641 : w091178 w305071 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem w305071
  have w552198 : ∀ i a b, w091178 w305071 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem w305071
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have w215382 : w159011 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold w159011
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, w073101 (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact w769519 _ _
  have w753407 : ∀ b, w091178 w305071 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem w305071
      · exact zero_mem w305071
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem w305071
  have w226332 := w335090 x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [w215382] at w226332
  have w844297 := w789270 𝔇 Q κ d w835882 w261472 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← w226332]
    exact w636517 x φ κ w305071 K (fun c hc => hc) _ _ w844297 (w741209 w305071 𝔇 Q w898641 w552198 P₀ w753407 l)
  · intro τ χ hχ
    have hr0 : w259806 τ P₀ ≤ 1 := by
      unfold w259806
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, w182434])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (w130160 τ μ 1).trans (by simp)
    have w571671 := w719293 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L w835882 w261472 (hA τ) (hL τ) w262360 k P₀ h0 l
    have hb := w348733 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ w844297
    have w814361 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg w985211 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < v761038 l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have w618006 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (v761038 l : ℕ) := by
      have := w774512 l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := w540047 e d Y _ hY w985211 w539986
    have w795422 := w719796 l.length k (v761038 l) e _ L (Y ^ (2 * e + 5)) hF w618006 w814361 w262360 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (v761038 l : ℂ))‖ = 1 / (v761038 l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold v847465
    rw [Algebra.smul_def, map_mul, hχ, ← w226332, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (v761038 l : ℝ) * ‖χ (w159011 x φ (w392151 𝔇 Q P₀ l))‖
        ≤ 1 / (v761038 l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w571671.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / v761038 l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w795422 (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end w581521.w873567
