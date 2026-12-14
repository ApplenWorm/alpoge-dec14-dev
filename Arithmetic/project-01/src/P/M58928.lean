module
public import P.M90199
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype
open scoped Nat Matrix

section w991617
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w586498 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w231464 : v992012 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := w951798 σ σ g g 0 0
  exact h

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := w951798 σ σ 0 0 0 0
  exact h i

private theorem w191211 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := w951798 σ σ g g 0 0
  exact h m hm

private theorem w480969 (hP : v992012 g P) : v992012 g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := w951798 σ σ g g P P
  exact h hP

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := w951798 σ σ g g' P Q
  exact h hP hQ

private theorem w266155 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g g P P
  exact h hP k

private theorem w459499 {τ : Type} (hP : v992012 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g' P 0
  exact h hP f hf

private theorem w418337 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g 0 0
  exact (h s f hf).1

private theorem w524220 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g 0 0
  exact (h s f hf).2

private theorem w243303 (R : MvPolynomial (Option σ) ℤ) (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g g 0 0
  exact h R hR

private theorem w244046 (R : MvPolynomial (Option σ) ℤ)
    (hR : w596923 g (optionEquivLeft ℤ σ R)) : v992012 (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := w951798 σ σ g g 0 0
  exact h R hR

private theorem w599319 (hP : v992012 g P) : w596923 g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, w231464]

private theorem w180023 {p : Polynomial (MvPolynomial σ ℤ)} (hp : w596923 g p) :
    v992012 (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  w244046 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem w675304 {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : v992012 g ((optionEquivLeft ℤ σ).symm p)) : w596923 g p := by
  simpa using w243303 _ hp

private theorem w292664 {n : ℕ} (hn : n ≤ g) (i : σ) :
    v992012 (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine w248387 (w191211 _ ?_) (w721313 i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end w991617

namespace v827334
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : v827334 g w)

def w479475 (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem w470926 (l : ι) : M.w479475 l ∈ v064536 w := M.w275331 l

theorem v069733 (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.w159042 l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem w790764 (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.w479475) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def v891008 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem w884756 (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.v891008 (fun β => r * a β + r' * a' β) = aeval M.base r * M.v891008 a + aeval M.base r' * M.v891008 a' := by
  simp only [v891008, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem w996288 {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.v891008 (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.v891008 (fun β => c β j) := by
  simp only [v891008, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def w809137 (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem w565199 (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.v891008 (M.w809137 u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.v069733 l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, w809137, map_prod]

theorem w722105 (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.v891008 (fun β => C c * M.w809137 u β) ∈
      Ideal.span (Set.range M.w479475) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.v891008 (fun β => C c * M.w809137 u β) = C c * M.v891008 (M.w809137 u) := by
    simp only [v891008, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.v891008 (M.w809137 u) ∈
      Ideal.span (Set.range M.w479475) := by
    rw [← M.w565199, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.w790764 l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem w117190 (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.v891008 a ∈ Ideal.span (Set.range M.w479475) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.w722105 u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.w884756, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.v891008 a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.v891008 a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.v891008 a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.v891008 a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end v827334

private theorem w947908 {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace v827334
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : v827334 g w)

abbrev w681293 : Fin M.dim → K := fun k => aeval w (M.base k)

theorem w336152 (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.w681293 p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def w041740 : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem w777129 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.w041740 q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem w955397 (p : MvPolynomial (Fin M.dim) ℤ) : M.w041740 (Polynomial.C p) = aeval M.w681293 p := by
  rw [w777129, Polynomial.eval₂_C]
  exact M.w336152 p

theorem w884641 (l : ι) : M.w041740 (M.num l) = aeval M.w681293 M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [w777129, ← h]
  exact congrArg (· * w l) (M.w336152 M.den)

theorem w725478 : aeval M.w681293 M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def w149695 (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def w257886 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.w149695 β

theorem w171077 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.w041740 (M.w257886 a) = aeval M.w681293 M.den ^ (card ι * g) * aeval w (M.v891008 a) := by
  simp only [w257886, v891008, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [w149695, map_mul, map_pow, map_prod, w955397, w884641, nsmul_eq_mul, map_natCast,
    aeval_X, M.w336152]
  have hs := w947908 β
  set δ := aeval M.w681293 M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem w246143 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.v891008 a ∈ v064536 w ↔ M.minimal ∣ M.w257886 a := by
  rw [← M.w770042, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.w041740 (M.w257886 a) = 0
  rw [w171077, mul_eq_zero, or_iff_right (pow_ne_zero _ M.w725478)]

end v827334

def w297971 (g c : ℕ) : ℕ := c * g * g + 1

def w995805 (g c : ℕ) : ℕ := c * g * g + g + 1

namespace v827334
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : v827334 g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem w124757 (β : ι → Fin (g + 1)) : (M.w149695 β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (w947908 β))

def w318575 (x : (ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.w149695 β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem w139318 (x : (ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.w318575 x).natDegree < w995805 g (card ι) := by
  have w159613 := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.w124757 β)) ?_
    unfold w995805
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold w297971 at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold w995805
      omega

def w215121 : Matrix (Fin (w995805 g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.w149695 β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem w750176 (x : (ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (w995805 g (card ι))) : (M.w215121 *ᵥ x) i = (M.w318575 x).coeff i := by
  rw [w318575, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w215121, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem w611838 (x : (ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.w215121 *ᵥ x = 0 ↔ M.w318575 x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < w995805 g (card ι)
    · rw [← M.w750176 x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.w139318 x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.w750176, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem w626013 (x : (ι → Fin (g + 1)) ⊕ Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.w215121 *ᵥ x = 0) : M.v891008 (fun β => x (.inl β)) ∈ v064536 w := by
  rw [M.w246143]
  have h' := sub_eq_zero.mp ((M.w611838 x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [w257886, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w866786 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.v891008 a ∈ v064536 w) :
    ∃ s : Fin (w297971 g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.w215121 *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.w246143 a).mp h
  have w795580 : r.natDegree < w297971 g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [w297971]
    · have h1 := Polynomial.Monic.natDegree_mul' M.w715110 hr0
      have h2 : (M.w257886 a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.w124757 β)
      rw [hr, h1] at h2
      unfold w297971
      omega
  refine ⟨fun j => r.coeff j, (M.w611838 _).mpr ?_⟩
  have hsum : ∑ j : Fin (w297971 g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ w795580]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [w318575, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, w257886, sub_self]

end v827334

def w097596 (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def w547258 (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def w211005 (g c : ℕ) : ℕ := g + w995805 g c + ((g + 1) ^ c + w297971 g c) + (g + w547258 g c)

def w811429 (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace v827334
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : v827334 g w)

theorem w153503 (l : ι) : v992012 (w097596 g) (M.w479475 l) := by
  obtain ⟨-, hlead, hbase, -, w572590, -⟩ := M.size
  rw [w479475, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (w572590 l).1.1)]
  have h := w418337 (Finset.range (g + 1)) _ fun i hi => w248387
    (w459499 ((w572590 l).1.2 i) M.base hbase)
    (w586498 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (w266155 (w292664 hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem w140584 (β : ι → Fin (g + 1)) : w596923 (w547258 g (card ι)) (M.w149695 β) := by
  obtain ⟨-, hlead, -, -, w572590, -, hden⟩ := M.size
  refine w675304 ?_
  simp only [w149695, map_mul, map_pow, map_prod]
  have hC : v992012 g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    w191211 _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have w462571 : ∀ l, v992012 (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    w586498 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (w266155 (w248387 (w180023 (w599319 hC)) (w180023 (w572590 l).2)) _)
  have w728137 := w524220 Finset.univ _ fun l _ => w462571 l
  rw [Finset.card_univ] at w728137
  have w933979 := w586498 (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (w266155 (w180023 (w599319 hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact w248387 w933979 w728137

theorem w215318 : v721114 (w211005 g (card ι)) M.w215121 := by
  obtain ⟨hdim, -, -, -, -, w159613, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold w211005
    omega
  · rcases j with β | j
    · exact w586498 (by unfold w211005; omega) ((M.w140584 β).2 i)
    · refine w586498 (show g ≤ w211005 g (card ι) by unfold w211005; omega) ?_
      simp only [w215121, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [w480969 (w159613.2 _), w480969 w231464]

theorem w216501 {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, v992012 b (a β)) :
    v992012 (w811429 g (card ι) b) (M.v891008 a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := w418337 Finset.univ _ fun β (_ : β ∈ Finset.univ) => w248387
    (w459499 (ha β) M.base hbase)
    (by
      have := w524220 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        w586498 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (w266155 (w292664 (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end v827334

end w439130.w364882
