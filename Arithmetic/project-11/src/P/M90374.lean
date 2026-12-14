import P.M04338
import P.M40515
import P.M98982

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w439130.V.w618655
open Fintype (card)

section w768123
variable {γ ι φ : Type}

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w572046 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w502933 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem w396325 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w661807]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private def w240705 : γ ⊕ ι → Option γ ⊕ w487073.v801307.w033810 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def w022765 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def w670968 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem w682429 (s : γ ⊕ ι →₀ ℕ) :
    w022765 s + w670968 s = s.sum fun _ e => e := by
  unfold w022765 w670968
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def w304684 (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ w487073.v801307.w033810 ι φ →₀ ℕ :=
  s.mapDomain w240705 + Finsupp.single (.inl none) (K - w022765 s) +
    Finsupp.single (.inr (.inl none)) (K - w670968 s)

private def w475112 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (w304684 K s) (P.coeff s)

private theorem w232939 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    w002467 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [w002467, eval₂_monomial]

private theorem w451253 {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ w022765 s * M ^ w670968 s := by
  unfold w022765 w670968 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem w401750 (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    w002467 c' x (w475112 φ K P) = (c' none * x (.inl none)) ^ K * w002467 c t P := by
  have w573381 : ∀ v, Sum.elim c' x (w240705 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [w240705, hc, hx]
  have w295639 : ∀ s ∈ P.support, w002467 c' x (monomial (w304684 K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * w002467 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := w682429 s
    have e1 : c' none ^ w022765 s * c' none ^ (K - w022765 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ w670968 s * x (.inl none) ^ (K - w670968 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [w232939, w232939, w304684,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [w573381, mul_pow, Finsupp.prod_mul, w451253, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [w475112, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl w295639

private theorem w103360 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : v992012 K P) :
    v992012 (2 * K) (w475112 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := w682429 s
    rw [w304684, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : w661807 (w475112 φ K P) ≤ w661807 P :=
      (w396325 _ _).trans_eq (by simp only [w502933]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end w768123

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w089294 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w003258.w086888 σ σ g g' P 0).1 h hP

private theorem w232189 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w003258.w086888 σ σ 0 0 0 0).2.2.1 i

private theorem w745277 (hP : v992012 g P) : v992012 g (-P) :=
  (w003258.w086888 σ σ g 0 P 0).2.2.2.2.1 hP

private theorem w704199 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (w003258.w086888 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem w838423 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w003258.w086888 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem v756821 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w003258.w086888 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem w526591 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w003258.w086888 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem w047009 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (s.card * g) (∏ i ∈ s, f i) :=
  ((w003258.w086888 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem w782305 {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : w596923 g q) (hr : v992012 g r) : v992012 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have w220495 : ∀ i ∈ Finset.range (q.natDegree + 1), v992012 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => w089294 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (w838423 (hq.2 i) (v756821 hr i))
  refine w089294 ?_ (w526591 _ _ w220495)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def w931249 (K A : ℕ) (w475032 : MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             w487073.v801307.w033810 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
      (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
          (w487073.v801307.w033810.v796865 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (w487073.v801307.w033810.v796865 f true)) ^ A
          * w730869 f)

private def w336729 (K e : ℕ) (w475032 w284578 : MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w260298 : φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             w487073.v801307.w033810 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * w284578 * w475032 * (∏ f, w260298 f) *
    (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
        (w487073.v801307.w033810.v796865 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def w800194 (K A : ℕ) (w475032 : MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ) :
    w487073.v801307.w658867 ζ φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
            (w487073.v801307.w033810.v796865 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (w487073.v801307.w033810.v796865 f true))
              ^ A * w730869 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (w487073.v801307.w033810.v796865 f false))
              ^ A * w730869 f))
    fun w031677 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, w260298 f) *
        (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
            (w487073.v801307.w033810.v796865 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (w487073.v801307.w033810.v796865 f true)) ^
            A * w730869 f) *
      (X (.inr (w487073.v801307.w033810.v796865 w031677.1 w031677.2.1)) * w603599 (w031677.1, w031677.2.2))

open Classical in
private theorem w154263 (𝒜 : w413887 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (w475032 w284578 : MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w002467 c' x w475032 = (c' none * x (.inl none)) ^ K * w002467 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w002467 c' x w284578 =
          (c' none * x (.inl none)) ^ K * w002467 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w002467 c' x (w260298 f) =
          (c' none * x (.inl none)) ^ K * w002467 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (w512847 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ w379032 : φ × ζ, w002467 c' x (w603599 w379032) =
          (c' none * x (.inl none)) ^ K * w002467 c t ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w487073.v801307.w033810 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w002467 c' x (w730869 f) = (c' none * x (.inl none)) ^ K *
          w002467 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    w487073.v801307.w807485 𝒜 A e (w931249 K A w475032 w260298 w730869) (w336729 K e w475032 w284578 w260298) (w800194 K A w475032 w260298 w730869
        w603599) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [w931249, map_mul, map_pow, w487073.v801307.w499047, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have w432456 := w487073.v801307.w663411 𝒜 hW c t Θ hΘ
    have w328628 : ∀ j s, w002467 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (w487073.v801307.w033810.v796865 f s)) ^
              A * w730869 f) =
        (c' none * x (.inl none)) ^ K *
          w487073.v801307.w604323 A x (w002467 c t 𝒜.D)
            (fun f => w002467 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, w487073.v801307.w499047, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        w487073.v801307.w604323, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [w931249, w336729, w432456, map_mul, map_pow, map_prod, w487073.v801307.w499047,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, w328628]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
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
          dsimp only [w800194, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, w487073.v801307.w499047, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628] at h'
          exact (w487073.v801307.w546326 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [w800194, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, w487073.v801307.w499047, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628] at h'
          exact (w487073.v801307.w905933 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [w800194, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, w487073.v801307.w499047, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628]
          exact (w487073.v801307.w905933 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [w800194, Option.elim]
          simp only [map_mul, map_pow, map_prod, w487073.v801307.w499047, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628]
          exact (w487073.v801307.w546326 hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem w676183 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {w475032 w284578 : MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ}
    {w260298 w730869 : φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ}
    {w603599 : φ × ζ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ} (hD : v992012 H w475032) (hP :
             v992012 H w284578)
    (hB : ∀ f, v992012 H (w260298 f)) (hE : ∀ f, v992012 H (w730869 f)) (w512847 : ∀ w379032, v992012 H (w603599 w379032)) :
    v992012 (4 * (g + 2) * (H + 2)) (w931249 K A w475032 w260298 w730869) ∧
      v992012 (4 * (g + 2) * (H + 2)) (w336729 K e w475032 w284578 w260298) ∧
      ∀ l, v992012 (4 * (g + 2) * (H + 2)) (w800194 K A w475032 w260298 w730869 w603599 l) := by
  have w702812 : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have w477127 : ∀ u v : Option γ ⊕ w487073.v801307.w033810 ι φ, v992012 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => w838423 (w232189 u) (w232189 v)
  have w206603 : v992012 (card φ * H) (∏ f, w260298 f) := by
    simpa using w047009 Finset.univ w260298 fun f _ => hB f
  have w831710 : v992012 (card φ * (1 + 1))
      (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
          (w487073.v801307.w033810.v796865 f false)) :
        MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ)) := by
    simpa using w047009 Finset.univ _ fun f _ => w477127 _ _
  have w105017 : ∀ (j : Fin 4) (s : Bool), v992012 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (w487073.v801307.w033810.v796865 f s)) ^ A *
          w730869 f :
        MvPolynomial (Option γ ⊕ w487073.v801307.w033810 ι φ) ℤ) := by
    intro j s
    simpa using w526591 Finset.univ _ fun f _ =>
      w838423 (w838423 (w232189 _) (v756821 (w232189 _) A)) (hE f)
  have w004937 : v992012 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, (X (.inr (w487073.v801307.w033810.v796865 f true)) * X (.inr
            (w487073.v801307.w033810.v796865 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    w838423 (w838423 (w838423 (w838423 (w838423 (v756821 (w232189 _) A) hD) w206603) w831710)
      (w232189 _)) (w232189 _)
  refine ⟨w089294 ?_ (w838423 (v756821 (w477127 _ _) (K + 1)) (w838423 w004937 (w105017 2 true))),
    w089294 ?_ (w838423 (w838423 (w838423 (w838423 (w838423 (w838423 (w838423
      (w477127 _ _) hP) hD) w206603) w831710) (w232189 _)) (v756821 (w477127 _ _) K))
      (v756821 (w232189 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := w704199 (w089294 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (w838423 (w232189 (.inr (.inr (.inr 1)))) (w105017 2 true)))
      (w089294 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (w745277 (w838423 (w232189 (.inr (.inr (.inr 0)))) (w105017 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have w509496 := w838423 (w838423 (w838423 (w838423
      (v756821 (w232189 (.inr (.inl none))) A) hD) w206603) w831710) (w232189 (.inr (.inr (.inr 1))))
    refine w089294 ?_ (w838423 (w838423 (v756821 (w477127 _ _) (K + 1)) w509496) hsub)
    nlinarith
  · have w509496 := w838423 (w838423 (w838423 (w838423
      (v756821 (w232189 (.inr (.inl none))) A) w206603) w831710)
      (w232189 (.inr (.inr (.inr 0))))) (w232189 (.inr (.inr (.inr 1))))
    refine w089294 ?_ (w838423 (w838423 (v756821 (w477127 _ _) (K + 1))
      (w838423 w509496 (w105017 2 true))) (w838423 (w232189 _) (w512847 _)))
    nlinarith

private theorem w174109 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) :
    w522146 a b ≤ G' b := by
  obtain ⟨⟨hmono, w350180⟩, hG'⟩ := h
  have w547274 : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (w350180 y)
  have w759487 : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (w547274 _)
  calc w522146 a b ≤ G b := w350180 b
    _ ≤ G (G^[8] b) := hmono (w759487 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem w784987 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ w522146 a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem w187355 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : w413887 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (w730030 : v992012 K 𝒜.D) (hPK : v992012 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, v992012 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (w485425 : ∀ w379032 : φ × ζ, v992012 K ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)))
    (w152082 : ∀ f, v992012 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, v992012 (4 * (g + 2) * (2 * K + 2)) den ∧
      v992012 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, v992012 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ w487073.v801307.w807485 𝒜 A e den cof
          num := by
  have hb := w676183 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (w103360 (φ := φ) K w730030) (w103360 (φ := φ) K hPK)
    (fun f => w103360 (φ := φ) K (hBK f)) (fun f => w103360 (φ := φ) K (w152082 f))
    (fun w379032 => w103360 (φ := φ) K (w485425 w379032))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, w154263 𝒜 hW K A e (w475112 φ K 𝒜.D)
    (w475112 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => w475112 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => w475112 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun w379032 => w475112 φ K ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => w401750 K _ w730030.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => w401750 K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => w401750 K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx w379032 => w401750 K _ (w485425 w379032).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => w401750 K _ (w152082 f).1 c' x c t hc hx

theorem w627152.w711094 : w426908 w003258.w341158 := by
  intro a G G' w424931 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨w105040, w948687, w931373, w917293⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : v992012 g (-𝒜.W.coeff 0) := w745277 (w948687.2 0)
  have hβ : ∀ f, v992012 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => w782305 (w917293 f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have w791419 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : v992012 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine w089294 ?_ (w047009 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have w152082 : ∀ f, v992012 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine w089294 ?_ (w838423 w105040 (w047009 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    w187355 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (w089294 (hgb.trans w791419) w105040) hPK (fun f => w089294 w791419 (hβ f))
    (fun w379032 => w089294 w791419 (w782305 (w931373 w379032.1 w379032.2) hr)) w152082
  have hT := (w784987 a g).trans (w174109 w424931 g)
  exact ⟨den, cof, num, w089294 hT h1, w089294 hT h2,
    fun l => w089294 hT (h3 l), hp⟩

end w403962.w820376.w057328
