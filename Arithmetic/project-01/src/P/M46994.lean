module
public import P.M07693

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def w293294 (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma w208885 (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma w764721 {i v : ι} (w573381 : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at w573381
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) w573381)

private lemma w700911 (hδ : ∀ v ∈ δ.vars, v ∉ X') (w006139 : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : w293294 X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v w573381
    have hv' := vars_mul (δ ^ k) (C c) w573381
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w006139)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma w794118 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (w136683 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (w006139 : δ.totalDegree ≤ s) (i : ι) : w293294 X' δ h s 1 (X i) := by
  classical
  refine ⟨w208885 i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [w136683 i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v w573381
      rcases Finset.mem_union.mp (vars_mul _ _ w573381) with w573381 | w573381
      · exact hδ v w573381
      · rw [w764721 w573381]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [w208885 (R := R) i]

private lemma w256421 (k : ℕ) : w293294 X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma w056800 {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : w293294 X' δ h s k p) (hp' : w293294 X' δ h s k p') :
    w293294 X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, w573381, hq, he, heq⟩ := hp
  obtain ⟨w760410, q₁', e', hv', hq', w681963, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk w760410), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (w681963 x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [w573381 v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma w025983 (w006139 : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : w293294 X' δ h s k p) (hp' : w293294 X' δ h s l p') :
    w293294 X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, w573381, hq, he, heq⟩ := hp
  obtain ⟨w618899, q₁', e', hv', hq', w681963, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w006139)) w618899)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk w618899), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [w573381 v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [w681963 x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma w521738 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (w136683 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (w006139 : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : w293294 X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using w700911 (h := h) hδ w006139 (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact w025983 w006139 ih (w794118 hδ hh w136683 w006139 i)

private lemma w136352 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (w136683 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (w006139 : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    w293294 X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w700911 (h := h) hδ w006139 (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact w025983 w006139 (w521738 hδ hh w136683 w006139 i (n i)) ih

private lemma w602121 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (w136683 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (w006139 : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : w293294 X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := w025983 w006139 (w700911 hδ w006139 c (m - ∑ i ∈ a.support, a i))
    (w136352 hδ hh w136683 w006139 a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem w839105 : w962916 := by
  intro ι _ R _ X' δ h s hδ hh w006139 w136683 q
  have key : w293294 X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (w293294 X' δ h s q.totalDegree)
      (fun _ _ => w056800) (w256421 _)
      fun v w573381 => w602121 hδ hh w136683 w006139 v _ (le_totalDegree w573381)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, w573381, hq, he, heq⟩ := key
  exact ⟨q₁, e, w573381, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end w439130.w611278
