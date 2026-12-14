module
public import P.M56476

@[expose] public section

noncomputable section

namespace w439130.V.v817492

open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def w800301 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma w508107 (n : ℕ) : w800301 wt n (0 : MvPolynomial σ S) := by
  simp [w800301]

private lemma w494896 {n : ℕ} {P Q : MvPolynomial σ S} (hP : w800301 wt n P)
    (hQ : w800301 wt n Q) : w800301 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma w802575 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : w800301 wt n' P) : w800301 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma w969148 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : w800301 wt n P)
    (hQ : w800301 wt n' Q) : w800301 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma w944608 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, w800301 wt n (f i)) : w800301 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w508107 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w494896 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma w758569 {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : w800301 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma w300340 {n : ℕ} {P : MvPolynomial σ S} (h : w800301 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra w713276
      have := h d (mem_support_iff.2 w713276)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def w728443 (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ w800301 wt (n + 1) (P - Q)

private lemma w728443.v834982 {n : ℕ} {P Q : MvPolynomial σ S} (h : w728443 wt n P Q) :
    w800301 wt n P := by
  have := w494896 wt (w758569 wt h.1) (w802575 wt n.le_succ h.2)
  simpa using this

private lemma w728443.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : w728443 wt n P Q)
    (h' : w728443 wt n' P' Q') : w728443 wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine w494896 wt ?_ ?_
  · exact w802575 wt (by omega) (w969148 wt h.2 (h'.v834982 wt))
  · exact w802575 wt (by omega) (w969148 wt (w758569 wt h.1) h'.2)

private lemma w728443.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : w728443 wt n P Q) (k : ℕ) :
    w728443 wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact w508107 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (w895879 : τ → ℕ)

private lemma w399065 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    w728443 w895879 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C w895879 c, by rw [sub_self]; exact w508107 w895879 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow w895879 k).mul w895879 ih

private lemma w623855 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    w800301 w895879 n (f (monomial a c)) ∧ weightedHomogeneousComponent w895879 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := w399065 wt w895879 f g hX a c
  refine ⟨w802575 w895879 ha (hc.v834982 w895879), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, w300340 w895879 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact w300340 w895879 (w802575 w895879 h (hc.v834982 w895879))

private lemma w356932 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : w800301 wt n P) :
    w800301 w895879 n (f P) ∧
      weightedHomogeneousComponent w895879 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨w944608 w895879 _ _ fun a ha => (w623855 wt w895879 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (w623855 wt w895879 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma w452463 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma w345285 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : w300491 p ι S) (x' : w300491 p ι (v129527 S fun _ : κ => m + 1))
    (φ : v129527 S (fun _ : ι => m + 1) →+* v129527 S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (w221785 : ∀ v : v973332 (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + w317477 p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine w452463 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact w221785 ⟨(l, i), hi⟩

theorem w385495 : w684324 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ w745081
  let φ : v129527 S (fun _ : ι => m + 1) →ₐ[S] v129527 S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have w000881 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, w968919]
    unfold ev
    congr 2
    funext v
    exact (w345285 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : v973332 (fun _ : ι => m + 1),
      w728443 (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2) (w724118 p m v.1.2)
        (φ (X v)) (v957874 p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [v957874, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2)
          _).C_mul _
    · change w652623 p m (w724118 p m v.1.2 + 1) (φ (X v) - v957874 p m J (X v))
      simpa [φ, aeval_X] using w745081 v
  rw [w000881]
  exact w356932 (fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2) _ φ (v957874 p m J)
    hX hQ

end w439130.V.v817492
