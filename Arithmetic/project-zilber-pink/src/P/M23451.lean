import P.M37478

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix Finset w581521 MvPowerSeries

structure w183498 {A : Type} [CommRing A] (m : ℕ) (P : ℕ → A → Prop) : Prop where
  up : ∀ {i j a}, P i a → i ≤ j → P j a
  sum : ∀ {ι : Type} {j} (s : Finset ι) {f : ι → A}, s.card ≤ m → (∀ i ∈ s, P j (f i)) → P (j + 1) (∑ i ∈ s, f i)
  add : ∀ {j a b}, P j a → P j b → P (j + 1) (a + b)
  mul : ∀ {j a b}, P j a → P j b → P (j + 2) (a * b)
  neg : ∀ {j a}, P j a → P j (-a)
  int : ∀ j {z : ℤ}, |z| ≤ m + 1 → P j z
namespace w183498
variable {A σ : Type} [CommRing A] {m j n R : ℕ} {P : ℕ → A → Prop} (F : w183498 m P)
include F
theorem v284890 (j) (h : n ≤ m + 1) : P j n := Int.cast_natCast (R := A) n ▸ F.int j (by rw [Nat.abs_cast]; omega)
theorem v665726 : P j 0 := Nat.cast_zero (R := A) ▸ F.v284890 j (by omega)
theorem v122109 : P j 1 := Nat.cast_one (R := A) ▸ F.v284890 j (by omega)
theorem one' (a b : Fin n) : P j ((1 : w427199 n A) a b) := by
  rw [one_apply]; split_ifs
  exacts [F.v122109, F.v665726]
theorem v454453 {x : σ → A} (h : ∀ i, P j (x i)) (μ : σ →₀ ℕ) : ∀ y k, j ≤ k → P k y → P (k + 2 * μ.degree) (y * μ.prod fun i e => x i ^ e) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν a b =>
    intro y k l u
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, ← mul_assoc, map_add, mul_add, ← add_assoc]
    exact b _ _ (by omega) (a y k l u)
  | single i e =>
    intro y k l u
    rw [Finsupp.prod_single_index (h := fun i e => x i ^ e) (pow_zero _), Finsupp.degree_single]
    induction e with
    | zero => simpa
    | succ e ih => exact pow_succ (x i) e ▸ mul_assoc y _ _ ▸ F.mul ih (F.up (h i) (l.trans (Nat.le_add_right _ _)))
theorem ev [Fintype σ] {S : Type} [CommRing S] (f : S →+* A) {x : σ → A} {p : MvPolynomial σ S} (d : p.totalDegree ≤ R)
    (c : (R + 1) ^ Fintype.card σ ≤ m) (u : ∀ μ, P j (f (p.coeff μ))) (h : ∀ i, P j (x i)) : P (j + 2 * R + 1) (p.eval₂ f x) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine F.sum _ ((card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (↑) (fun μ v => Fintype.mem_piFinset.2 fun i =>
    mem_range_succ_iff.2 ((MvPolynomial.monomial_le_degreeOf i v).trans ((p.degreeOf_le_totalDegree i).trans d)))
    DFunLike.coe_injective.injOn).trans (by simpa using c)) fun μ v => F.up (F.v454453 h μ _ _ le_rfl (u μ)) ?_
  have : μ.degree ≤ R := (MvPolynomial.le_totalDegree v).trans d
  omega
theorem det {M : w427199 n A} (c : n.factorial ≤ m) (h : ∀ a b, P j (M a b)) : P (j + 2 * n + 3) M.det := by
  have : ∀ (s : Finset (Fin n)) (π : Fin n → Fin n), P (j + 2 * s.card) (∏ i ∈ s, M (π i) i) := fun s π => by
    induction s using Finset.cons_induction with
    | empty => exact F.v122109
    | cons a s n ih => rw [prod_cons, card_cons]; exact F.mul (F.up (h _ _) (Nat.le_add_right _ _)) ih
  rw [det_apply']
  exact F.sum _ (by simpa [Fintype.card_perm] using c) fun π _ => F.mul (F.int _ (by simp)) (by simpa using this univ π)
theorem v580090 (c : n ≤ m) {u v : Fin n → A} (a : ∀ i, P j (u i)) (b : ∀ i, P j (v i)) : P (j + 3) (∑ i, u i * v i) :=
  F.sum _ ((card_fin n).trans_le c) fun i _ => F.mul (a i) (b i)
theorem ad {L : w148367 n} (c : n ≤ m ∧ ∀ i a b, |L.c i a b| ≤ m) {v : w295602 n A} (h : ∀ i, P j (v i)) (a b) : P (j + 3) (ad L A v a b) := by
  rw [w581521.ad, Matrix.sum_apply]
  exact F.v580090 c.1 h fun i => F.int _ ((c.2 i a b).trans (by omega))
end w183498

variable {σ : Type} [DecidableEq σ] {m j k : ℕ} {P : ℕ → ℂ → Prop} {a b : MvPowerSeries σ ℂ}
def T (k j : ℕ) (P : ℕ → ℂ → Prop) (a : MvPowerSeries σ ℂ) : Prop := ∀ ν : σ →₀ ℕ, ν.degree < k → P j (coeff ν a)
omit [DecidableEq σ] in
theorem T.le {k'} (h : T k' j P a) (e : k ≤ k') : T k j P a := fun ν l => h ν (l.trans_le e)
variable (F : w183498 m P) (c : 2 ^ k ≤ m)
include F
theorem w513931 (μ : σ →₀ ℕ) {z} (h : P j z) : T k j P (monomial μ z) := fun ν _ => by
  rw [coeff_monomial]; split_ifs
  exacts [h, F.v665726]
include c
theorem v401834 {ν : σ →₀ ℕ} (e : ν.degree ≤ k) (h : ∀ z : _ × _, z.1.degree + z.2.degree = ν.degree → coeff z.1 a = 0 ∨
    P j (coeff z.1 a) ∧ P j (coeff z.2 b)) : P (j + 3) (coeff ν (a * b)) := by
  rw [coeff_mul]
  refine F.sum _ ((card_le_card_of_injOn (t := Iic ν) Prod.fst (fun z v => mem_Iic.2 (le_self_add.trans_eq
    (HasAntidiagonal.mem_antidiagonal.1 v))) fun z v y w q => Prod.ext q (add_left_cancel
    ((HasAntidiagonal.mem_antidiagonal.1 v).trans (q ▸ HasAntidiagonal.mem_antidiagonal.1 w).symm))).trans ?_) fun z v =>
    (h z (by rw [← HasAntidiagonal.mem_antidiagonal.1 v, map_add])).elim (fun q => by rw [q, zero_mul]; exact F.v665726) fun q => F.mul q.1 q.2
  rw [Finsupp.card_Iic]
  exact (prod_le_prod' fun i _ => (Nat.card_Iic _).trans_le Nat.lt_two_pow_self).trans ((prod_pow_eq_pow_sum _ _ _).trans_le
    ((Nat.pow_le_pow_right two_pos e).trans c))
theorem w790612 : w183498 m fun j => T (σ := σ) k (2 * j) P :=
  ⟨fun h e ν l => F.up (h ν l) (by omega), fun s _ c h ν l => by
    rw [map_sum]; exact F.up (F.sum s c fun i v => h i v ν l) (by omega),
    fun h h' ν l => F.up (F.add (h ν l) (h' ν l)) (by omega), fun h h' ν l => F.up (v401834 F c l.le fun z e =>
      .inr ⟨h _ (by omega), h' _ (by omega)⟩) (by omega), fun h ν l => F.neg (h ν l), fun j z h => map_intCast (C (σ := σ) (R := ℂ)) z ▸
        w513931 F 0 (F.int _ h)⟩
theorem w411060 (h : T (k + 1) j P a) (h0 : coeff 0 a = 0) (h' : T k j P b) : T (k + 1) (j + 3) P (a * b) := fun ν l =>
  v401834 F c (by omega) fun z e => or_iff_not_imp_left.2 fun q =>
    have := mt (Finsupp.degree_eq_zero_iff z.1).1 fun y => q (y ▸ h0); ⟨h _ (by omega), h' _ (by omega)⟩
omit [DecidableEq σ]
theorem w430741 (i : σ) (h : T (k + 1) j P a) : T k (j + 2) P (pderiv i a) := fun ν e => by
  rw [coeff_pderiv, ← Nat.cast_succ]
  have := Finsupp.le_degree i ν
  exact F.mul (h _ (by rw [map_add, Finsupp.degree_single]; omega)) (F.v284890 _ (by have := k.lt_two_pow_self; omega))
theorem w744698 (w136914 : ∀ j z, P j z → P j z⁻¹) (h0 : P j (coeff 0 a)) (h : ∀ i, T k j P (pderiv i a)) : T (k + 1) (j + 2) P a := fun ν e => by
  by_cases z : ν = 0
  · exact z ▸ F.up h0 (by omega)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single i 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm⟩
  rw [map_add, Finsupp.degree_single] at e
  have := Finsupp.le_degree i ν
  have := F.mul (h i ν (by omega)) (w136914 _ _ (F.v284890 (n := ν i + 1) _ (by have := k.lt_two_pow_self; omega)))
  rwa [coeff_pderiv, ← Nat.cast_succ, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (ν i).succ_ne_zero)] at this
omit F c
theorem w833574 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (d : Derivation ℤ R R) {r : R} (n : ℕ) : ∀ p : Polynomial ℤ, p.natDegree < n →
    p ≠ 0 → Polynomial.aeval r p = 0 → d r = 0 := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p l z e
    have q : p.natDegree ≠ 0 := fun q => z (by rw [Polynomial.eq_C_of_natDegree_eq_zero q] at e ⊢; simp_all)
    have := d.map_aeval p r
    rw [e, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at this
    exact this.elim (ih _ ((Polynomial.natDegree_derivative_lt q).trans_le (by omega))
      (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero q)) id

end w399838.w814828
