module
public import P.M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
namespace w761738
open w357961 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem v387158 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem w201631 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem v648556 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem w579418 : house (0 : F) = 0 := by
  unfold house
  simp

theorem w313712 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem w462571 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using w313712
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (v387158 _ _).trans (mul_le_mul_of_nonneg_right ih (w201631 _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem v960297 (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def w530122 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def w629505 (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem w758390 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (w629505 ι d) (w530122 θ d l) (Finsupp.single l 1) := by
  unfold w530122
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (w629505 ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (w629505 ι d) (l, a))
  simpa [w629505] using this

theorem w179732 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (w530122 θ d l) 1 := by
  unfold w530122
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem w509766 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * w530122 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (w201631 _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [v960297, map_mul, map_pow, ← v960297, ← v960297]
      refine (v387158 _ _).trans (mul_le_mul ?_ (hP _) (w201631 _) (by positivity))
      refine (w462571 _ _).trans ((pow_le_pow_left₀ (w201631 _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, v960297, map_zero, w579418]
      positivity
  unfold w530122
  rw [Finset.mul_sum, coeff_sum, v960297, map_sum]
  refine (v648556 _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def w424761 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => w530122 θ d l) (monomial m 1)

theorem w897732 (θ : 𝓞 F) (d : ℕ) {ι : Type} : w424761 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold w424761
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem w931415 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    w424761 θ d (Finsupp.single a b + f) = w530122 θ d a ^ b * w424761 θ d f := by
  unfold w424761
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def w767388 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (w629505 ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem w773007 (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : w767388 θ d P v e H) (a : ι) (b : ℕ) :
    w767388 θ d (w530122 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : w530122 θ d a ^ (b + 1) * P = (w530122 θ d a ^ b * P) * w530122 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (w758390 θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (w179732 θ d a)
      convert this using 1
      omega
    · intro n
      have := w509766 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem w600425 (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    w767388 θ d (w424761 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [w897732]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using w313712
      · rw [v960297, map_zero, w579418]
        simp
  | single_add a b f ha hb ih =>
    rw [w931415]
    have := w773007 θ d M hM hM1 _ _ _ _ ih a b
    have w410163 : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [w410163]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def w344991 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => w530122 θ d l) (w475112 (Δ : 𝓞 F) k P)

theorem w193666 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    w475112 Δ (k + 1) P = C Δ * w475112 Δ k P := by
  unfold w475112
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem w816686 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (w629505 ι d) (w424761 θ d m) m :=
  (w600425 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem w479413 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (w344991 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (w629505 ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (w629505 ι d) n).sum fun _ t => t) *
      (w424761 θ d (Finsupp.weight (w629505 ι d) n)).coeff n := by
  classical
  have w220495 : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => w530122 θ d l) (monomial m c) = C c * w424761 θ d m := by
    intro m c
    unfold w424761
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold w344991 w475112
  rw [map_sum, coeff_sum]
  simp_rw [w220495, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (w629505 ι d) n → (w424761 θ d m).coeff n = 0 := by
    intro m w713276
    by_contra hc
    exact w713276 (w816686 θ d m hc).symm
  by_cases h0 : Finsupp.weight (w629505 ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (w629505 ι d) n)]
    · intro m _ w713276
      rw [hz m w713276, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have w713276 : m ≠ Finsupp.weight (w629505 ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m w713276, mul_zero]

theorem w115575 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem w600771 (d k : ℕ) : k * w066321 d + k * d + k * d * w066321 d + w066321 d ≤ w330191 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have w578897 : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have w999239 : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w110546 : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have w780940 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * w066321 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold w066321
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk w999239)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk w110546).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have w800264 : k * d * w066321 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold w066321
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk w780940)
  have w029086 : w066321 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold w066321
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul w578897 w999239))
  have E : w330191 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold w330191
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 w800264 w029086
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem w363841 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (w795580 : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((w344991 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * v023688 Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with w357003
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have w260099 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have w159769 : 0 ≤ v023688 Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (w344991 θ d Δ k P).coeff n = 0
  · rw [hz, v960297, map_zero, w579418, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * v023688 Δ := mul_nonneg (Nat.cast_nonneg _) w159769
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) w260099))
    linarith
  set m := Finsupp.weight (w629505 ι d) n with hm
  have hc := w479413 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have w062960 : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans w795580
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have w400209 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [v960297, map_pow, map_intCast]
    refine (w462571 _ _).trans ((pow_le_pow_left₀ (w201631 _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((w424761 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((w600425 θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ w400209 w062960)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have w728137 : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (w424761 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [v960297, map_mul, map_mul, ← v960297, ← v960297, ← v960297]
    refine (v387158 _ _).trans ?_
    refine mul_le_mul ?_ h3 (w201631 _) (by positivity)
    refine (v387158 _ _).trans ?_
    exact mul_le_mul h1 h2 (w201631 _) (by positivity)
  have w463900 : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (w424761 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) w400209, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) w728137)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have w403622 : Real.log A ≤ B := hB m
  have w065503 : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have w970660 : Real.log D = v023688 Δ := rfl
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left w065503 w532320
  rw [w970660] at w463900
  linarith

end Final

theorem v044035 : w000218 := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B w795580 hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => w344991 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, w115575] at hn
    have w536135 : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := w479413 θ d Δ k (ρ q.1) n
    change (w344991 θ d Δ k (ρ q.1)).coeff n ≠ 0 at w536135
    rw [hc] at w536135
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul w536135)
    have hS := right_ne_zero_of_mul w536135
    have hh := (w600425 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (w629505 ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (w795580 q.1)
  · intro q n
    rw [w115575]
    refine (hT.w292465 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := w363841 d k θ Δ (ρ q.1) B hB0 (w795580 q.1) (hB q.1) n
    have hX := w435928 F
    have hc0 : (0 : ℝ) ≤ w066321 d := Nat.cast_nonneg _
    have hΔ := hT.w870490
    have hθ := hT.hθ
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * w066321 d + k * d + k * d * w066321 d + w066321 d : ℕ) : ℝ) ≤ (w330191 d k : ℝ) := by
      exact_mod_cast w600771 d k
    push_cast at hN
    have w674330 : (k : ℝ) * v023688 Δ ≤ k * (w066321 d * w959740 F) := mul_le_mul_of_nonneg_left hΔ w532320
    have w399631 : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (w066321 d * w959740 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ w579870) w532320
    have w514551 : (k : ℝ) * d ≤ k * d * w959740 F := by nlinarith [mul_nonneg w532320 w579870]
    have w532452 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ w959740 F by linarith)
    change Real.log (max 1 (house (((w344991 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + w066321 d * w959740 F ≤ B + w330191 d k * w959740 F
    nlinarith
  · intro i
    rw [w193666 _ _ _ (w795580 i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * w344991 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (w344991 θ d Δ k (ρ i)).support, monomial n' (co ((w344991 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, w115575, eq_intCast, zsmul_eq_mul]
    ring

end w761738

theorem w968937 : w000218 := w761738.v044035

end w439130
