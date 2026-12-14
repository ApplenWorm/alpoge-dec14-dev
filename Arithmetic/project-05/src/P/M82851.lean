module
public import P.M48614
public import P.M35996
public import P.M81379
public import P.M26415

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open MvPolynomial w439130.V.v801307
open w439130.w966260.w930355 (w526300 w748342 w856059 w289370 w187810 w423254)
open Fintype (card)

namespace w967222

def v812463 (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ v810589 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def w975327 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def w800166 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem w885883 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    w975327 s + w800166 s = s.sum fun _ n => n := by
  unfold w975327 w800166
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem w188148 {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ w975327 s * w ^ w800166 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold w975327 w800166 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def v089293 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1) * X (.inl none) ^ (K - w975327 s) *
    X (.inr (.inl none)) ^ (K - w800166 s)

theorem w285687 {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    w021680 c' x (v089293 φ K P) = (c' none * x (.inl none)) ^ K * w021680 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [v089293, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := w885883 s
  have hs' := (le_totalDegree hs).trans hK
  have w990265 : (Sum.elim c' x ∘ v812463 γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [v812463, hc, hx]
  have h1 : c' none ^ K = c' none ^ w975327 s * c' none ^ (K - w975327 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ w800166 s * x (.inl none) ^ (K - w800166 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [w021680, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, w990265, eval₂_monomial,
    w188148, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : v992012 a P) : v992012 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w165102 {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : v992012 b P)
    (hK : b ≤ K) : v992012 (2 * K) (v089293 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (w856059 _ _).trans ?_⟩
  · have hd := w885883 s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - w975327 s)) (X (.inr (.inl none)) ^ (K - w800166 s) : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - w975327 s) : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
      (rename (v812463 γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (v812463 γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have w123109 : ∀ (v : Option γ ⊕ v810589 ι φ) (k : ℕ), w526300 (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, w289370]
            rfl
          refine (w748342 _ _).trans ?_
          rw [w123109, mul_one]
          refine (w748342 _ _).trans ?_
          rw [w123109, mul_one]
          refine (w748342 _ _).trans ?_
          rw [C_apply, w289370, rename_monomial, w289370]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = w526300 (X i : MvPolynomial σ ℤ) from rfl, X, w289370]; norm_num⟩

theorem w248387 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w266155 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P) (k : ℕ) :
    v992012 (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

theorem w524220 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, v992012 k (f i)) :
    v992012 (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact w248387 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem w418337 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, v992012 k (f i)) :
    v992012 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (w856059 _ _).trans ?_⟩
  calc ∑ i ∈ s, w526300 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem w480969 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P) : v992012 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (w423254 P).le.trans hP.2⟩

theorem w815197 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 a Q) :
    v992012 (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (w187810 _ _).trans ?_
  rw [w423254, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem w782305 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : w596923 g q) (hy : v992012 g y) : v992012 ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := w418337 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => w586498 (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (w248387 (hq.2 i) (w266155 hy i))
  rw [Finset.card_range] at h
  exact w586498 (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def w843812 (A K : ℕ) (w475032 : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
      (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f)

def w859425 (e K : ℕ) (w475032 w284578 : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) (w260298 : φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * w284578 * w475032 * (∏ f, w260298 f) *
    (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def w757038 (A K : ℕ) (w475032 : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) : v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (v810589.v796865 f false)) ^ A * w730869 f))
    fun w031677 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, w260298 f) *
        (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f) *
      (X (.inr (v810589.v796865 w031677.1 w031677.2.1)) * w603599 (w031677.1, w031677.2.2))

open w439130.V.v801307.w966555 Classical in
theorem w494999 (𝒜 : v748001 γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (w475032 w284578 : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w021680 c' x w475032 = (c' none * x (.inl none)) ^ K * w021680 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w021680 c' x w284578 = (c' none * x (.inl none)) ^ K * w021680 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w021680 c' x (w260298 f) = (c' none * x (.inl none)) ^ K * w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (w512847 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ w379032 : φ × ζ, w021680 c' x (w603599 w379032) =
          (c' none * x (.inl none)) ^ K * w021680 c t ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w021680 c' x (w730869 f) = (c' none * x (.inl none)) ^ K *
          w021680 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    w807485 𝒜 A e (w843812 A K w475032 w260298 w730869) (w859425 e K w475032 w284578 w260298) (w757038 A K w475032 w260298 w730869 w603599) := by
  unfold w843812 w859425 w757038
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, w499047, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have w432456 := w663411 𝒜 hW c t Θ hΘ
    have w328628 : ∀ j s, w021680 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (v810589.v796865 f s)) ^ A * w730869 f) =
        (c' none * x (.inl none)) ^ K *
          w604323 A x (w021680 c t 𝒜.D) (fun f => w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, w499047, Sum.elim_inr, hE R c' x c t hc hx, map_prod, w604323,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [w432456, map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, w328628]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628] at h'
          exact (w546326 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628] at h'
          exact (w905933 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628]
          exact (w905933 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628]
          exact (w546326 hu hD' (by ring)).mpr (hs f s i)


theorem w785592 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have w850987 : 1000 ≤ G^[2] g := hG.1.w397981 g
  have a1 : g + 1 ≤ G^[1] g := hG.1.v269580 g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.v049081 a2 ((by norm_num : 3 ≤ 1000).trans w850987)
  have w462446 : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans w850987) (by norm_num)
  have w560602 : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.v904578 w462446 a3
  have w531508 : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.v707039 w560602 (hG.1.up w462446 (by norm_num))
  have w142267 := hG.1.v904578 w531508 w531508
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.v904578 (hG.1.up ((by norm_num : 20 ≤ 1000).trans w850987) (by norm_num)) w142267
  exact hG.le a7 (by norm_num)

end w967222

open w967222 in
theorem w184258 : w967222 := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨w826361, w703229, hzb, w480332⟩ := hS
  have hw := w480969 (w703229.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have w333139 : g ≤ (g + 1) ^ 3 := by nlinarith
  have w728137 : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => w782305 (w480332 f) hw
  have w951392 : v992012 ((g + 1) ^ 3) 𝒜.D := w586498 w333139 w826361
  have w571457 : ∀ f, v992012 ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => w586498 h2 (hβ' f)
  have iZ : ∀ w379032 : φ × ζ, v992012 ((g + 1) ^ 3) ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)) := fun w379032 =>
    w586498 h2 (w782305 (hzb w379032.1 w379032.2) hw)
  have w370917 : v992012 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    w586498 ((Nat.le_add_left _ g).trans (w728137 _ (by simpa using hφ))) (w524220 _ _ fun f _ => hβ' f)
  have w680519 : ∀ f, v992012 ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    w586498 (w728137 _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (w248387 w826361 (w524220 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ v810589 ι φ, v992012 M (X v) := fun v => w586498 (by omega) (w721313 v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, v992012 K P → v992012 M (v089293 φ K P) := fun hP =>
    w586498 (by omega) (w165102 φ hP le_rfl)
  have hfin := w785592 hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨w843812 A K (v089293 φ K 𝒜.D) (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    w859425 e K (v089293 φ K 𝒜.D) (v089293 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    w757038 A K (v089293 φ K 𝒜.D) (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun w379032 => v089293 φ K ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    w494999 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => w285687 _ w951392.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => w285687 _ w370917.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => w285687 _ (w571457 f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx w379032 => w285687 _ (iZ w379032).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => w285687 _ (w680519 f).1 c' x c t hc hx)⟩
  · unfold w843812
    refine w586498 (le_trans ?_ hfin) (w248387 (w266155 (w248387 (hX _) (hX _)) _)
      (w248387 (w248387 (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _) (hH w951392))
        (w524220 _ _ fun f _ => hH (w571457 f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)) (hX _))
        (w418337 _ _ fun f _ => w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (w680519 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold w859425
    refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w248387 (w248387 (w248387
      (w248387 (w248387 (w248387 (hX _) (hX _)) (hH w370917)) (hH w951392)) (w524220 _ _ fun f _ => hH (w571457 f)))
      (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)) (w266155 (w248387 (hX _) (hX _)) _))
      (w266155 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | w031677)
    · refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w266155 (w248387 (hX _) (hX _)) _)
        (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _) (hH w951392))
          (w524220 _ _ fun f _ => hH (w571457 f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)))
        (w815197 (w248387 (hX _) (w418337 _ _ fun f _ =>
            w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (w680519 f))))
          (w248387 (hX _) (w418337 _ _ fun f _ =>
            w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (w680519 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w266155 (w248387 (hX _) (hX _)) _)
        (w248387 (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _)
          (w524220 _ _ fun f _ => hH (w571457 f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _))
          (hX _)) (w418337 _ _ fun f _ => w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (w680519 f)))))
        (w248387 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end w439130.V.w618655.v477383
