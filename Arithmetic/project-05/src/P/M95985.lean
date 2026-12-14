module
public import P.M98637
public import P.M61191
public import P.M43385

@[expose] public section

noncomputable section
namespace w387988.w430892.w393598
open NumberField Height MvPolynomial w351061 w439130.V AdmissibleAbsValues

theorem v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (hy : y ∈ z.A) (hi : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := z.v939105 hy hi
  rw [mul_inv_cancel₀ h0, z.v511997] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

theorem w221808 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : v294081 K F) (a : ℚ)
    (ha : (a : K) ∈ z.A) : z.val (a : K) = a := by
  have h1 : (a.den : K) * (a : K) = (a.num : K) := by exact_mod_cast Rat.den_mul_eq_num a
  have h2 := z.v939105 (natCast_mem z.A a.den) ha
  rw [h1, z.v245946, z.v009364] at h2
  have hd : (a.den : F) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  rw [show (a : F) = a.num / a.den from Rat.cast_def a, h2, mul_div_cancel_left₀ _ hd]

theorem w171694 {K F σ : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : v294081 K F)
    (hq : ∀ a : ℚ, (a : K) ∈ z.A) (x : σ → K) (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℚ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ F) a]
    exact ⟨hq a, w221808 z a (hq a)⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.v854966 hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.v939105 hp.1 (hx i), hp.2]⟩

theorem w150053 (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (y : P.K) : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y := by
  by_contra h
  have h' : AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim y ρ) :=
    AlgebraicIndependent.option_iff.2 ⟨hρ, h⟩
  exact w159965.w084953 P.w107538 _
    (h'.comp (finSuccEquiv P.n) (finSuccEquiv P.n).injective)

theorem w691002 {K : Type} [Field K] [CharZero K] {n : ℕ} (ρ : Fin n → K) {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ), aeval ρ (Q (Fin.last L)) ≠ 0 ∧
      ∑ l, aeval ρ (Q l) * y ^ (l : ℕ) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hy
  have hQ : ∀ l, ∃ Q : MvPolynomial (Fin n) ℚ, aeval ρ Q = (p.coeff l : K) := fun l => by
    have h : (p.coeff l : K) ∈ (aeval (R := ℚ) ρ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff l).2
    exact (AlgHom.mem_range _).1 h
  choose Q hQ using hQ
  refine ⟨p.natDegree, fun l => Q l, ?_, ?_⟩
  · rw [hQ, Fin.val_last, Polynomial.coeff_natDegree]
    exact fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  · simp only [hQ]
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun l => (p.coeff l : K) * y ^ l)]
    simpa [Algebra.smul_def] using hp

theorem w216135 (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (F : Type) [Field F] [NumberField F] :
    ∃ (G : Finset P.K) (E C : ℝ), 0 ≤ E ∧ ∀ z : v294081 P.K F, (∀ g ∈ G, g ∈ z.A) →
      (∀ a : ℚ, (a : P.K) ∈ z.A) → (∀ i, ρ i ∈ z.A) →
        logHeight (fun b => z.val (P.x b)) ≤
          E * logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) + C := by
  classical
  have hrel := fun b => w691002 ρ (w150053 P hρ (P.x b))
  choose L Q hlead hsum using hrel
  have w774704 := fun b => w159965.w567001 (K := F) (Q b)
  choose e C hC using w774704
  refine ⟨Finset.univ.image (fun b => P.x b) ∪
      Finset.univ.image (fun b => (aeval ρ (Q b (Fin.last (L b))))⁻¹), ∑ b, (e b : ℝ),
    ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b),
    Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, fun z hG hq w970267 => ?_⟩
  set w : Fin P.n → F := fun i => z.val (ρ i)
  have hx : ∀ b, P.x b ∈ z.A := fun b => hG _ (by simp)
  have w715335 := fun b l => w171694 z hq ρ w970267 (Q b l)
  have w432456 : ∀ b, logHeight₁ (z.val (P.x b)) ≤
      Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
        (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b) := fun b => by
    have hinv := hG (aeval ρ (Q b (Fin.last (L b))))⁻¹ (by simp)
    have hlv : aeval w (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← (w715335 b _).2]
      exact (v122144 z (w715335 b _).1 hinv (hlead b)).1
    have hrel : ∑ l, aeval w (Q b l) * z.val (P.x b) ^ (l : ℕ) = 0 := by
      have h := congrArg z.val (hsum b)
      have hs := w387988.w607049.w618655.w459132.v082918 z Finset.univ (fun l => aeval ρ (Q b l) * P.x b ^ (l : ℕ))
        fun l => mul_mem (w715335 b l).1 (pow_mem (hx b) _)
      rw [z.v767216, hs.2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [z.v939105 (w715335 b l).1 (pow_mem (hx b) _), z.v855644 (hx b), (w715335 b l).2]
    have h1 := w159965.w043190 (fun l => aeval w (Q b l)) hlv _ hrel
    have h2 := hC b w
    linarith
  calc logHeight (fun b => z.val (P.x b)) ≤ ∑ b, logHeight₁ (z.val (P.x b)) :=
        w159965.w243799 _
    _ ≤ ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
          (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b)) :=
        Finset.sum_le_sum fun b _ => w432456 b
    _ = (∑ b, (e b : ℝ)) * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) +
          ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring

end w387988.w430892.w393598
