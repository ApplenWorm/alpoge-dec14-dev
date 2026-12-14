import P.M36312

noncomputable section
namespace w439130.w906888.w080456
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev w451582 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def v530034 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (w451582 j) 1

def w532678 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem w537144 (J : Finset (Fin (r * k))) (i : Fin r) :
    v530034 J i = (J.filter fun j => w451582 j = i).card := by
  simp [v530034, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem w611063 (J : Finset (Fin (r * k))) : (v530034 J).degree = J.card := by
  simp [v530034, map_sum]

theorem w468136 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (v530034 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (w451582 j) := by
  rw [v530034, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem w511828 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    v530034 (w532678 (k := k) μ) = μ := by
  ext i
  rw [w537144]
  have : ((w532678 (k := k) μ).filter fun j => w451582 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [w532678, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem w104577 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ w891010 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [w891010, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem w474894 {m : ℕ} (I : w489830 m (r * k)) : v530034 I.1 ∈ w891010 r m := by
  rw [w104577, w611063]
  exact I.2

def w537411 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem w537411.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : w537411 a p) (hq : w537411 b q) : w537411 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem w925154 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : w537411 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem w661385 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : w537411 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem w044079 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : w537411 1 p) (n : ℕ) : w537411 n (p ^ n) := by
  induction n with
  | zero => exact w925154 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def w983724 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem w336167 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    w537411 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact w925154 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (w044079 (w661385 (hΦ i)) _).mul ih

theorem w908213 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    w983724 Φ μ ν = 0 :=
  w336167 hΦ ν μ h

theorem w243902 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem w759122 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * w983724 Φ μ ν := by
  rw [w243902, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, w983724]

theorem w933660 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ w891010 r m, T.coeff ν * w983724 Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [w759122]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [w104577, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [w908213 hΦ (by omega), mul_zero]

section w090445
variable {F : Type} [Field F]

def w231151 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def w128203 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (v530034 J) (c J)

theorem w102015 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    w576920 s (monomial (v530034 J) a) =
      ∑ I ∈ J.powerset, monomial (v530034 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (w451582 j)) := by
  rw [w576920, aeval_monomial, w468136]
  have w081924 : ∀ j : Fin (r * k),
      (C (s (w451582 j)) + X (w451582 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (w451582 j) + C (s (w451582 j)) := fun _ => add_comm _ _
  simp only [w081924]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (w451582 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (v530034 I) 1 := by
    rw [v530034, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem w437918 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    w576920 s (w128203 c) = ∑ I, monomial (v530034 I) (w231151 s c I) := by
  have h1 : w576920 s (w128203 c) = ∑ J, w576920 s (monomial (v530034 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [w102015, w231151, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have w462571 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [w462571, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold w733528
  split_ifs
  · rfl
  · simp

theorem w335946 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (w128203 c) := by
  rw [v080867, w128203, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, w468136, w733528, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem w099176 {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (w576920 s (w128203 c))).coeff μ =
      ∑ I : w489830 m (r * k), w983724 Φ μ (v530034 I.1) * w231151 s c I.1 := by
  rw [w437918, map_sum, coeff_sum]
  simp_rw [w759122, mul_comm (w231151 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : w231151 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [w908213 hΦ (by rw [w611063]; omega), zero_mul]

end w090445

end w439130.w906888.w080456
