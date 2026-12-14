module
public import P.M86713

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Polynomial w439130.V.w618655

private structure w362884 (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  w745277 : ∀ a, size (-a) = size a
  w704199 : ∀ a b, size (a + b) ≤ size a + size b
  w838423 : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma w362884.w736259 (N : w362884 R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.w745277 b]; exact N.w704199 _ _

private lemma w362884.w526591 (N : w362884 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.w704199 _ _).trans (Nat.add_le_add_left ih _)

private lemma w362884.w047009 (N : w362884 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.w838423 _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma w362884.w993207 (N : w362884 R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.w745277]

private def w026542 : w362884 ℤ where
  size := Int.natAbs
  size_zero := rfl
  w745277 := Int.natAbs_neg
  w704199 := Int.natAbs_add_le
  w838423 a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def w808576 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma w280439 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w808576 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma w245055 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ w808576 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma w633955 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ w808576 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := w245055 N w P a

private lemma w311019 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    w808576 N.size w (P + Q) ≤ w808576 N.size w P + w808576 N.size w Q := by
  classical
  rw [w280439 N w (MvPolynomial.support_add (p := P) (q := Q)),
    w280439 N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    w280439 N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.w704199 (P.coeff a) (Q.coeff a))

private lemma w898578 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    w808576 N.size w (-P) = w808576 N.size w P := by
  simp [w808576, N.w745277]

private lemma w213812 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    w808576 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [w280439 N w MvPolynomial.support_monomial_subset]
  simp

private lemma w973541 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    w808576 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w808576 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w808576]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w311019 N w _ _).trans (Nat.add_le_add_left ih _)

private lemma w503976 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    w808576 N.size w (P * Q) ≤ w808576 N.size w P * w808576 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : w808576 N.size w P * w808576 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [w808576, w808576, Finset.sum_mul_sum]
  rw [h, e]
  refine (w973541 N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (w973541 N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (w213812 N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.w838423 _ _) (hw _ _)
    _ = _ := by ring

private lemma w424653 (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (r : R) : w808576 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact w213812 N w 0 r

private def w362884.lift (N : w362884 R) (w : (σ →₀ ℕ) → ℕ) (w579066 : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    w362884 (MvPolynomial σ R) where
  size := w808576 N.size w
  size_zero := by simp [w808576]
  w745277 := w898578 N w
  w704199 := w311019 N w
  w838423 := w503976 N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (w424653 N w 1).trans (by simpa using Nat.mul_le_mul N.size_one w579066)

private def w975913 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma w832350 (t : ℕ) : w975913 t (0 : σ →₀ ℕ) ≤ 1 := by simp [w975913]

private lemma w534417 (t : ℕ) (a b : σ →₀ ℕ) :
    w975913 t (a + b) ≤ w975913 t a * w975913 t b := by
  rw [w975913, w975913, w975913,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def w892801 {γ : Type} (t : ℕ) : w362884 (MvPolynomial γ ℤ) :=
  w026542.lift (w975913 t) (w832350 t) (w534417 t)

private lemma w301915 (r : ℤ) (hr : r ≠ 0) : 1 ≤ w026542.size r := Int.natAbs_pos.mpr hr

private lemma w924819 {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (w892801 t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ w975913 t a := Nat.one_le_pow _ _ ht
  exact (w633955 w026542 (w975913 t) w301915
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma w320449 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : v992012 b
    r) :
    (w892801 t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma w272538 {γ : Type} (t m : ℕ) : (w892801 t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (w424653 w026542 (w975913 t) _).trans (by simp [w026542, w975913])

private lemma w259024 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : w596923 b g) (m k : ℕ) : (w892801 t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((w892801 t).w838423 _ _).trans ?_
    have h1 : (w892801 t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (w272538 t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (w320449 t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (w892801 t).size_zero]
    exact Nat.zero_le _


private lemma w362884.v756821 (N : w362884 R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.w838423 _ _).trans (Nat.mul_le_mul_right _ ih)

private def w889350 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma w274071 (N : w362884 R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : w889350 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma w986685 (N : w362884 R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ w889350 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma w937279 (N : w362884 R) (s : ℕ) (p q : R[X]) :
    w889350 N.size s (p + q) ≤ w889350 N.size s p + w889350 N.size s q := by
  classical
  rw [w274071 N s (Polynomial.support_add (p := p) (q := q)),
    w274071 N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    w274071 N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.w704199 (p.coeff k) (q.coeff k))

private lemma w664663 (N : w362884 R) (s : ℕ) (p : R[X]) :
    w889350 N.size s (-p) = w889350 N.size s p := by
  simp [w889350, N.w745277]

private lemma w074382 (N : w362884 R) (s k : ℕ) (r : R) :
    w889350 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [w274071 N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma w629419 (N : w362884 R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    w889350 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, w889350 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [w889350]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w937279 N s _ _).trans (Nat.add_le_add_left ih _)

private lemma w463850 (N : w362884 R) (s : ℕ) (p q : R[X]) :
    w889350 N.size s (p * q) ≤ w889350 N.size s p * w889350 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : w889350 N.size s p * w889350 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [w889350, w889350, Finset.sum_mul_sum]
  rw [h, e]
  refine (w629419 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (w629419 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (w074382 N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.w838423 _ _) (pow_add s i j).le
    _ = _ := by ring

private def w362884.w986286 (N : w362884 R) (s : ℕ) : w362884 R[X] where
  size := w889350 N.size s
  size_zero := by simp [w889350]
  w745277 := w664663 N s
  w704199 := w937279 N s
  w838423 := w463850 N s
  size_one := by
    rw [← monomial_zero_one]
    exact (w074382 N s 0 1).trans (by simpa using N.size_one)

private lemma w337417 (N : w362884 R) (s : ℕ) (r : R) :
    (N.w986286 s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (w074382 N s 0 r).trans (by simp)

private lemma w161589 (N : w362884 R) (s : ℕ) : (N.w986286 s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (w074382 N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma w725165 {A : Type} [CommRing A] (S : w362884 A) (f g : A[X]) (m n w439279 w269095 : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ w439279) (hg : ∀ k, S.size (g.coeff k) ≤ w269095) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (w269095 ^ m * w439279 ^ n) := by
  have w220495 : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ w269095 ^ m * w439279 ^ n := by
    intro p
    rw [S.w993207]
    refine (S.w047009 _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, w269095 := Finset.prod_le_prod fun i _ => ?_
        _ = w269095 ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, w439279 := Finset.prod_le_prod fun i _ => ?_
        _ = w439279 ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.w526591 _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), w269095 ^ m * w439279 ^ n := Finset.sum_le_sum fun p _ => w220495 p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma w967096 {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma w718837 {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : w786816 b (w502969 a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, w277181 a x m i ^ e m)) := by
  have w795580 : (w502969 a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (w502969 a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (w967096 _ e w795580).trans hb
  unfold w786816
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (w502969 a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have w428092 : (w502969 a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [w502969, Polynomial.map_prod]
  have w295639 : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have w728137 := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [w295639] at w728137
  rw [w428092, resultant_C_mul_left, w728137, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, w277181, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma w794381 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    w786816 b (g.map φ) e = (w786816 b g e).map φ := by
  rw [show (w786816 b g e).map φ = mapRingHom φ (w786816 b g e) from rfl]
  unfold w786816
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma w006199 {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : w596923 b g) (k : ℕ) :
    (w892801 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (w892801 (γ := γ) t).w986286 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change w889350 (w892801 t).size 1 (hasseDeriv m g) ≤ _
    rw [w274071 (w892801 t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact w259024 t b ht g hg m k
      _ = _ := by simp
  calc _ = (w892801 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := w986685 (w892801 t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.w047009 _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.v756821 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma w323446 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : w596923 b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((w892801 t).w986286 s).size (w786816 b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (w892801 (γ := γ) t).w986286 s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold w786816
  refine w725165 S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (w337417 (w892801 t) s _).trans (w320449 t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.w838423 _ _).trans (Nat.mul_le_mul (w161589 (w892801 t) s)
        ((w337417 (w892801 t) s _).trans (w006199 t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.w736259 _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma w713612 (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have w694113 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have w033666 : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have w574061 : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma w684574 (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma w693857 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : w596923 b g) :
    (w786816 b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := w323446 g e he hg 1 (K + 1) le_rfl (by omega)
  rw [w684574, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra w713276
  have hw : (K + 1) ^ k ≤ ((w892801 1).w986286 (K + 1)).size (w786816 b g e) :=
    calc (K + 1) ^ k ≤ (w892801 1).size ((w786816 b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (w924819 1 le_rfl _ w713276)
      _ ≤ _ := w986685 (w892801 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma w911707 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : w596923 b g) (k : ℕ) :
    v992012 (9 * b ^ 3) ((w786816 b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (w892801 t).size ((w786816 b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := w323446 g e he hg t 1 ht le_rfl
    rw [w684574, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := w986685 (w892801 t) 1 (w786816 b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := w633955 w026542 (w975913 (K + 1)) w301915 hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have w911673 : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have w694113 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have w033666 : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact w911673.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((w786816 b g e).coeff k).support,
        (((w786816 b g e).coeff k).coeff a).natAbs =
          (w892801 1).size ((w786816 b g e).coeff k) := by
      simp [w892801, w362884.lift, w808576, w026542, w975913]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := w713612 n b hn

theorem w467938 : w090816 :=
  ⟨fun _ _ _ b a x e _ hb => w718837 b a x e hb,
    fun _ _ _ _ φ _ b g e => w794381 φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨w693857 g e he hg, w911707 g e hn he hg⟩⟩

end w439130.V.w121505
