import P.M05259
import P.M28784

noncomputable section

open Metric Set

namespace w439130.w705092.Cone
open v746865
open w772194 (v506607 w142498)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma w557432 {s : K} (hs : s ∈ R) (φ : w703009 R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [w703009.val, hs]

private lemma v939105 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : w703009 R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [w557432 hs, w557432 ht, w557432 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma v855644 {s : K} (hs : s ∈ R) (e : ℕ) (φ : w703009 R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [w557432 hs, w557432 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  rw [w557432 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma v422543 {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (w713276 : s ≠ 0) (φ : w703009 R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := v939105 hs hi φ
  rw [mul_inv_cancel₀ w713276, v511997, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma w521862 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w644810 (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + w142498 ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + w142498 ξ := le_add_of_nonneg_right (w521862 ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + w142498 ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ w142498 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + w142498 ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + w142498 ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + w142498 ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma w369208 {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : w166840 X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.w418478 (g i)) (hf : U.w750543 f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * w142498 (fun i => g i x) ^ m) : U.w418478 f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := w644810 U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + w142498 (U.p x) := fun x => le_add_of_nonneg_right (w521862 _)
  have w203956 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + w142498 (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + w142498 (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + w142498 (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + w142498 (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + w142498 (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + w142498 (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + w142498 (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + w142498 (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * w142498 (fun i => g i x) ≤
      S * (1 + w142498 (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show w142498 (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + w142498 (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (w203956 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + w142498 (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * w142498 (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (w521862 _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * w142498 (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + w142498 (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (w521862 _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma w381703 {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma w500137 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    w142498 (fun p : ι × κ => a p.1 * b p.2) = w142498 a * w142498 b := by
  simp only [w142498, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma w795980 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : w142498 (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = w142498 a * (w142498 b * w142498 d) := by
  have h := w500137 a (fun q : κ × μ => b q.1 * d q.2)
  rw [w500137 b d] at h
  exact h

private lemma w740007 {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have w428469 : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma w291016 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (w713276 : g i ≠ 0) (φ : w703009 R) : 0 < w142498 (φ.v821038 g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.v821038 g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := v422543 hg hi w713276 φ
  simp only [w703009.v821038]
  positivity

private lemma w501347 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : w703009 R) :
    ‖φ.val (g i)‖ ^ 2 ≤ w142498 (φ.v821038 g) :=
  Finset.single_le_sum (f := fun j => ‖φ.v821038 g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem w387298 : w278454 := by
  intro _ _ k K _ _ _ _ n c P A a w384715 R U w604799 w066773 w812574 _ w318535 w447218 w688553 _ M j e r hex
  obtain ⟨h, ⟨w938110, w579418, C, hC⟩, w713276⟩ := hex
  have hw : ∀ i, A.w i ∈ R := w318535.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have w633072 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (w318535.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => w633072 b ((A.w667821 b).2.mem i).1
  have w138407 : ∀ b, v516291 (a b) (A.z b) ∈ R ∧ (v516291 (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [v516291, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (w318535.2.2 b).2.2.2 i
  have hL : ∀ b, w569275 A a b ∈ R ∧ (w569275 A a b)⁻¹ ∈ R := by
    intro b
    have h1 := w318535.2.2 b
    refine ⟨?_, ?_⟩
    · show A.w907786 b / v516291 (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (w138407 b).2
    · show (A.w907786 b / v516291 (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (w138407 b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * w569275 A a b with w885043
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (w812574 b).1⟩
    show (A.σ b ^ c * w569275 A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (w318535.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with w591657
  have w638893 : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (w447218 4 p).1
  obtain ⟨b₀, -⟩ := w066773.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨w384715 b₀ 0⟩
  have hu : ∀ φ : w703009 R, w142498 (φ.v821038 (A.w ∘ A.o)) = 1 + w142498 (U.p φ) := by
    intro φ
    rw [w688553.proj]
    simp only [w142498, w703009.v821038, Fin.sum_univ_succ, Function.comp_apply, A.one, v511997, norm_one, one_pow]
    rfl
  have hP : ∀ φ : w703009 R, 0 < 1 + w142498 (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (w521862 _)
  have hW : ∀ φ : w703009 R, w142498 (φ.v821038 W) = 1 + w142498 (φ.v821038 (P.w 4)) := by
    intro φ
    simp only [w142498, w703009.v821038, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v511997, norm_one, one_pow]
  have hV : ∀ φ : w703009 R, 0 < w142498 (φ.v821038 V) := fun φ => w291016 V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : w703009 R), 0 < w142498 (φ.v821038 (P.w i)) := fun i φ =>
    w291016 _ (w384715 b₀ i) (w447218 i _).1 (w447218 i _).2 ((w604799 b₀).1 i).1 φ
  obtain ⟨w118869, w224719, w416207⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : w703009 R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + w142498 (U.p φ)) := by
    have := fun b => w688553.w483221 (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + w142498 (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + w142498 (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have w354342 : ∀ φ : w703009 R, Real.exp (target A P a U c M j e r φ) *
      (w142498 (φ.v821038 (P.w 0)) ^ j * w142498 (φ.v821038 (P.w 4)) ^ e * (1 + w142498 (U.p φ)) ^ (c * M)) =
        w142498 (φ.v821038 V) ^ M * w142498 (φ.v821038 (P.w 1)) ^ j * (1 + w142498 (φ.v821038 (P.w 4))) ^ r := by
    intro φ
    have := w740007 (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, v847804, v056680.v456095, v056680.w641148, w166840.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have w137697 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (w142498 (φ.v821038 (P.w 0)) ^ j * w142498 (φ.v821038 (P.w 4)) ^ e * (1 + w142498 (U.p φ)) ^ (c * M)) ≤
        max C 0 * (w142498 (φ.v821038 V) ^ M * w142498 (φ.v821038 (P.w 1)) ^ j * (1 + w142498 (φ.v821038 (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← w354342 φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (w384715 b₀ 0) ^ j * P.w 4 (w384715 b₀ 4) ^ e with w657862
  have w020529 : u ∈ R := R.mul_mem (R.pow_mem (w447218 0 _).1 _) (R.pow_mem (w447218 4 _).1 _)
  have w050064 : u⁻¹ ∈ R := by
    rw [w657862, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (w447218 0 _).2 _) (R.pow_mem (w447218 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((w604799 b₀).1 0).1) (pow_ne_zero _ ((w604799 b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with w281082
  have w967377 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (w447218 1 p).1
    · exact w638893 p
    · exact w050064
  have w468081 : ∀ φ : w703009 R, w142498 (fun i => φ.val (G i)) =
      w142498 (φ.v821038 V) + (w142498 (φ.v821038 (P.w 1)) + (w142498 (φ.v821038 W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [w142498, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, w703009.v821038]
  have w741160 : U.w418478 h := by
    refine w369208 U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => w688553.w998366 _ (w967377 i)) w938110 (fun φ hφ => ?_)
    set S := w142498 (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := w521862 _
    have hn1 := w521862 (φ.v821038 V)
    have hn2 := w521862 (φ.v821038 (P.w 1))
    have hn3 := w521862 (φ.v821038 W)
    have w520164 : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := w468081 φ
    have w361248 : w142498 (φ.v821038 V) ≤ S := by linarith
    have w828293 : w142498 (φ.v821038 (P.w 1)) ≤ S := by linarith
    have w328628 : 1 + w142498 (φ.v821038 (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have w391890 : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← v939105 w020529 w050064, mul_inv_cancel₀ hu0, v511997, norm_one, one_pow]
    have w382363 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (w142498 (φ.v821038 V) ^ M * w142498 (φ.v821038 (P.w 1)) ^ j * (1 + w142498 (φ.v821038 (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (w137697 φ hφ)
      have w107972 : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (w384715 b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (w384715 b₀ 4))‖ ^ 2) ^ e := by
        rw [w657862, v939105 (R.pow_mem (w447218 0 _).1 _) (R.pow_mem (w447218 4 _).1 _), v855644 (w447218 0 _).1,
          v855644 (w447218 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [w107972]
      calc (‖φ.val (P.w 0 (w384715 b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (w384715 b₀ 4))‖ ^ 2) ^ e
          ≤ w142498 (φ.v821038 (P.w 0)) ^ j * w142498 (φ.v821038 (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (w501347 _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (w501347 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (w521862 _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, w391890, mul_one]
      _ ≤ max C 0 * (w142498 (φ.v821038 V) ^ M * w142498 (φ.v821038 (P.w 1)) ^ j * (1 + w142498 (φ.v821038 (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right w382363 w520164
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 w361248 _) (pow_le_pow_left₀ hn2 w828293 _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [w521862 (φ.v821038          (P.w 4))]) w328628 _)
            (pow_nonneg (by linarith [w521862 (φ.v821038 (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS w520164
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have w613953 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact w713276 (funext H)
    exact ⟨φ, by_contra fun h' => hφ (w579418 φ h'), hφ⟩
  obtain ⟨f, w029106, hf⟩ := w688553.w833226 h w741160 w613953
  refine ⟨f, w029106, fun O b hO B hB w503436 l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (w118869 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (w447218 1 _).1 _) (R.pow_mem (w638893 _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (w447218 0 l).1 _) (R.pow_mem (w447218 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have w346909 : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have w036682 : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((w812574 b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (w569275 A a b' / w569275 A a b) * V b := by
        have w262360 := (w812574 b).1
        have w732630 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have w133151 : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using w503436 p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (w569275 A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' w036682 M) (mul_le_mul' le_rfl (pow_le_pow_left' w133151 r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ w346909 _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (w569275 A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ w346909 _
  have hg : w142498 (φ.v821038 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.v821038 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [w703009.v821038]
      rw [v939105 (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (w447218 1 _).1 _) (R.pow_mem (w638893 _) _)),
        v939105 (R.pow_mem (w447218 1 _).1 _) (R.pow_mem (w638893 _) _), v855644 (hS q.1).1, v855644 (w447218 1 _).1,
        v855644 (w638893 _)]
    rw [ev, w795980 (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [w142498, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := w381703 (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have w537358 := w381703 (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have w012486 := w381703 (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have w951878 : w142498 (φ.v821038 V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : w142498 (φ.v821038 (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have w638097 : 1 + w142498 (φ.v821038 (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have w152520 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [v939105 (R.mul_mem (R.pow_mem (w447218 0 l).1 _) (R.pow_mem (w447218 4 p).1 _)) (R.pow_mem (hσ b) _),
      v939105 (R.pow_mem (w447218 0 l).1 _) (R.pow_mem (w447218 4 p).1 _), v855644 (w447218 0 l).1, v855644 (w447218 4 p).1,
      v855644 (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have w143865 := (hpos 0 φ).le
  have w520164 := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (w142498 (φ.v821038 (P.w 0)) ^ j * w142498 (φ.v821038 (P.w 4)) ^ e * (w118869 * (1 + w142498 (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (w501347 _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (w501347 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg w143865 _)) (pow_le_pow_left₀ (sq_nonneg _) (w416207 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg w143865 _) (pow_nonneg w520164 _))) w152520
    _ = w118869 ^ (c * M) * (‖h φ‖ ^ 2 *
          (w142498 (φ.v821038 (P.w 0)) ^ j * w142498 (φ.v821038 (P.w 4)) ^ e * (1 + w142498 (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ w118869 ^ (c * M) * (max C 0 *
          (w142498 (φ.v821038 V) ^ M * w142498 (φ.v821038 (P.w 1)) ^ j * (1 + w142498 (φ.v821038 (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (w137697 φ hφ) (pow_nonneg w224719 _)
    _ ≤ w118869 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [w951878, e1, w638097]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg w224719 _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 w537358 (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) w012486
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) w537358))
    _ = _ := by ring

end w439130.w705092.Cone
