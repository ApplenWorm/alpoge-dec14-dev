module
public import P.M61271
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882.v695077
open MvPolynomial w439130.V.w618655 Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w002308 (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem w058986 {k : ℕ} {s : σ →₀ ℕ} : s ∈ w002308 σ k ↔ ∀ i, s i ≤ k := by
  rw [w002308, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem w244493 (k : ℕ) : (w002308 σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [w002308]

theorem w664966 {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ w002308 σ k :=
  w058986.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def v139867 {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × w002308 σ k') (ι × w002308 σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def v324270 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × w002308 σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : w002308 σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def w029893 {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × w002308 σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem w154515 {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : v324270 k (w029893 k x) = x := by
  funext i
  calc v324270 k (w029893 k x) i = ∑ s ∈ w002308 σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (w002308 σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => w664966 (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem w654295 {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × w002308 σ k → Λ) :
    v324270 k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • v324270 k (w j) := by
  funext i
  simp only [v324270, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem w028034 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × w002308 σ k → ℤ) (i : ι) :
    w110843 Λ (v324270 k c i) = v324270 k (fun q => (c q : Λ)) i := by
  simp [v324270, w110843, map_monomial]

theorem w297162 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × w002308 σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (w110843 Λ) *ᵥ v324270 k c) m).coeff t =
      ∑ q : ι × w002308 σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, v324270, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [w110843, coeff_map]

theorem w963043 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × w002308 σ k → Λ) (m : μ) (t : w002308 σ k') :
    ((v139867 A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (w110843 Λ) *ᵥ v324270 k c)
        m).coeff t := by
  rw [w297162]
  rfl

theorem w402624 {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ w002308 σ k) {t : σ →₀ ℕ} (ht : t ∉ w002308 σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [w058986]
    intro i
    have h1 := w058986.mp (w664966 hp (mem_support_iff.mpr h)) i
    have h2 := w058986.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem w990547 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × w002308 σ k → Λ}
    (hc : (v139867 A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (w110843 Λ) *ᵥ v324270 k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ w002308 σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [w963043] at this
    simpa using this
  · rw [w297162, Finset.sum_eq_zero fun q _ => by
      rw [w402624 (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem w091764 (p : MvPolynomial σ ℤ) : w110843 ℤ p = p := by
  simp [w110843, MvPolynomial.map_id]

theorem w936671 {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × w002308 σ k → ℤ} (hc : v139867 A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ v324270 k c = 0 := by
  have hT : (v139867 A k (k + g)).map (Int.cast : ℤ → ℤ) = v139867 A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := w990547 (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (w110843 ℤ) = A := Matrix.ext fun m i => w091764 (A m i)
  rwa [hA'] at h

theorem w415162 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (w110843 Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (v139867 A k k').map (Int.cast : ℤ → Λ) *ᵥ w029893 k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [w963043, w154515 hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem w775949 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem w748090 {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, v992012 g (A m i)) (p : μ × w002308 σ k') (q : ι × w002308 σ k) :
    |v139867 A k k' p q| ≤ 2 ^ g := by
  simp only [v139867, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast w775949 (hA _ _) _
  · simp

theorem w317014 {ι : Type} {k K : ℕ} (c : ι × w002308 σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    v992012 (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (v324270 k c i) := by
  have w295639 : ∀ s : w002308 σ k, v992012 (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : v992012 K (C (c (i, s)) : MvPolynomial σ ℤ) := (w951798 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, v992012 k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (w951798 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((w951798 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (w951798 σ σ _ _ _ 0).1 (w058986.mp s.2 j) h1
    have hP := ((w951798 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : v992012 (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (w951798 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (w951798 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((w951798 σ (w002308 σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : w002308 σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => w295639 s).1
  rw [Finset.card_univ, Fintype.card_coe, w244493] at hsum
  exact hsum

end w439130.w364882.v695077
