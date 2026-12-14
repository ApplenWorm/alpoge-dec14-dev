import Mathlib
import P.M94474

set_option autoImplicit false
noncomputable section

namespace w581521.w704916
open Matrix

section w082992
variable {M : Type} [AddCommGroup M]

theorem w146292 (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem w773340 (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def w647089 (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem w799327 (m : ℕ) (x : M) : w647089 T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [w647089]
  | succ m ih =>
    rw [w647089, Finset.sum_range_succ, LinearMap.add_apply, ← w647089, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem w282068 (w589363 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, w647089 T m x = 0 → x = 0 := by
  apply w146292 sep
  intro x hx
  choose y hy using w773340 T hT
  have e : w647089 T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [w647089, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have w073250 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one w073250.symm] at this
    exact_mod_cast this
  have w388209 := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at w388209
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← w388209]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply w589363
  rw [← map_zsmul, ← hx', hx]

theorem w743940 (w589363 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, w647089 T 3 x = 0 → x = 0 := by
  apply w146292 sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : w647089 T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [w647089, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := w589363 _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply w589363
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem w521064 (w589363 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := w282068 T hT w589363 sep m hm (T x - x) (by rw [w799327, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have w828013 := ih (T ^ 3) (w773340 T hT 3) h3
    have := w743940 T hT w589363 sep (T x - x) (by rw [w799327, w828013, sub_self])
    exact sub_eq_zero.mp this

end w082992

section w929888
open MvPolynomial
variable {n : ℕ}

def w765522 (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem w583737 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (w765522 R g p) = w765522 S g (map f p) := by
  have : (map f).comp (w765522 R g).toRingHom = (w765522 S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [w765522]
    · intro i; simp [w765522, map_sum]
  exact RingHom.congr_fun this p

theorem w002770 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((w765522 R g)^[k] p) = (w765522 S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, w583737]

theorem w195816 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    w765522 R g (C a) = C a := by simp [w765522]

theorem w289621 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (w765522 ℤ γ)^[j] p = p) : w765522 ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, w765522 ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [w765522, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, w765522 ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, w765522 ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [w195816]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have w589363 : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra w713276
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr w713276) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := w521064 w589363 sep j hj (w765522 ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem w193113 (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨w966260, h1, w087246, e1⟩ := hp
    obtain ⟨N2, h2, w105579, e2⟩ := hq
    refine ⟨w966260 * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * w087246 + C (w966260 : ℤ) * w105579, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem w484316 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (w765522 ℚ γ)^[j] p = p) : w765522 ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := w193113 p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (w765522 ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (w765522 ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, w195816, ih]
  have hq' : (w765522 ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [w002770, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (w289621 γ h3 j hj q hq')
  rw [w583737, hq, map_mul, w195816] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def w118167 (w702372 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange w702372 (map_zero w702372) P.coeff)

theorem w025182 (w702372 : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (w118167 w702372 P).coeff m = w702372 (P.coeff m) := rfl

theorem w312116 (w702372 : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    w118167 w702372 (P + Q) = w118167 w702372 P + w118167 w702372 Q := by
  ext m; rw [w025182, MvPolynomial.coeff_add, MvPolynomial.coeff_add, w025182, w025182, map_add]

theorem w043839 (w702372 : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    w118167 w702372 (w765522 ℂ γ P) = w765522 ℚ γ (w118167 w702372 P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), w765522 R γ (monomial u b) =
        C b * map (Int.castRingHom R) (w765522 ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [w583737, map_monomial, map_one, ← w195816 γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : w118167 w702372 (monomial u a) = monomial u (w702372 a) := by
      ext m; rw [w025182, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [w025182, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, w312116, w312116, hp, hq, map_add]

theorem w921349 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (w765522 ℂ γ)^[j] P = P) : w765522 ℂ γ P = P := by
  have hi : ∀ (w702372 : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      w118167 w702372 ((w765522 ℂ γ)^[k] P) = (w765522 ℚ γ)^[k] (w118167 w702372 P) := by
    intro w702372 k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, w043839]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro w702372
  have h1 := w484316 γ h3 j hj (w118167 w702372 P) (by rw [← hi, hP])
  rw [← w043839] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [w025182] at h2
  rw [map_sub, h2, sub_self]

end w929888

section w508901
open MvPolynomial
variable {n : ℕ}

def w738973 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem w814528 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    w582664 (Int.castRingHom ℂ) g Q = w738973 g (map (Int.castRingHom ℂ) Q) := by
  unfold w582664
  rw [w738973, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem w756554 {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : w738973 (g * h) p = w738973 h (w738973 g p) := by
  have : w738973 (g * h) = (w738973 h).comp (w738973 g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [w738973, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem w201976 {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : w738973 (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : w738973 (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [w738973, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem w616426 {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (w738973 A)^[j] p = w738973 (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, w201976]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, w756554]

theorem w475973 {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : w738973 M p = w738973 M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (w738973 M⁻¹) h
  rwa [← w756554, ← w756554, e, w201976, w201976] at this

theorem w182604 {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem w868388 {m : ℕ} (L : w148367 m) (v : w295602 m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [w581521.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def w634282 {m : ℕ} (L : w148367 m) : w295602 m ℂ →ₗ[ℂ] w427199 m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [w581521.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [w581521.ad, Finset.smul_sum, smul_smul]

theorem w838641 {m : ℕ} (L : w148367 m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : w295602 m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (w634282 L) =
      (LinearMap.mulRight ℂ A).comp ((w634282 L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : w295602 m ℂ) = fun k => ((Pi.single i (1 : ℤ) : w295602 m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : w295602 m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, w868388, w868388]
    have w694113 : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← w694113, ← w694113, h]
  exact LinearMap.congr_fun key x

end w508901

section w592772
open MvPolynomial
open w933418 (v088177 Frame)

theorem w198281 (D : w063846) (g h : w473129 D.n) : w964983.v930430 D (g * h) = w964983.v930430 D g * w964983.v930430 D h := by
  ext i j; simp [w964983.v930430, Matrix.mul_apply]

theorem w119797 (D : w063846) : w964983.v930430 D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [w964983.v930430, Matrix.one_apply, h]

theorem w289912 (D : w063846) (γ : w473129 D.n) (y : w295602 D.n ℝ) : v337716 (v089970 γ y) = w964983.v930430 D γ *ᵥ v337716 y := by
  funext i; simp [v337716, v089970, w964983.v930430, Matrix.mulVec, dotProduct]

theorem w251740 {D : w063846} {s : v088177} {l : ℕ} {H : w692049.w555103 s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : v601406 H 𝒬) (w617340 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : w473129 D.n) (hA : w323984 D.L D.y₀ γ) (h3 : w217210 3 γ.1 1) :
    w738973 (w964983.v930430 D γ) (w738973 E₀ (map (Int.castRingHom ℂ) Q)) = w738973 E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, w148330, w441061, -⟩ := w617340
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := w182604 hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := w964983.v930430 D γ with w948971
  set A' := w964983.v930430 D γ⁻¹
  have w188998 : A * A' = 1 := by rw [← w198281, mul_inv_cancel, w119797]
  have w057948 : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := w838641 D.L γ.1 hA.1
  have w909670 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have w049670 : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [w441061] at hx ⊢
    intro y' hy'
    have hm : y' ∈ v089970 γ '' v202846 D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', w417329, rfl⟩ := hm
    have e : ad D.L ℂ (v337716 (v089970 γ y'')) * A = A * ad D.L ℂ (v337716 y'') := by
      rw [w289912]; exact (w057948 _).symm
    show ad D.L ℂ (v337716 (v089970 γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' w417329
    show A *ᵥ (ad D.L ℂ (v337716 y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (v337716 y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, w909670, sub_self]
    have h1 := w049670 _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have w462571 : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have w491427 : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := w909670 y
    have w573381 : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← w148330, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, w057948]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, w148330, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [w573381, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have w690464 : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', w188998, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have w803736 : ∀ i : ℕ, Lie.v298013 H.L (G ^ i) := by
    intro i
    refine ⟨w690464.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, w491427, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have w034648 : w476069.v364617 c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have w017507 : ∀ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), w738973 k q = q := by
    intro k hk
    have := (((hc ℂ w034648 k).1).mp hk).2 Q hQ
    rwa [w814528] at this
  choose δ w386953 k w009056 w145475 using fun i : ℕ => hS (G ^ i) (w803736 i)
  have w286148 : ∀ a b : ℕ, a < b → w738973 (G ^ a) q = w738973 (G ^ b) q → ∃ j, 0 < j ∧ w738973 (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, w756554] at e
    exact (w475973 _ (w690464.pow a) e).symm
  obtain ⟨a, b, w713276, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, w386953 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have w371967 : w738973 (G ^ a) q = w738973 (G ^ b) q := by
    rw [w145475 a, w145475 b, w756554, w756554, w017507 _ (w009056 a), w017507 _ (w009056 b), hδ]
  obtain ⟨j, hj, w602861⟩ : ∃ j, 0 < j ∧ w738973 (G ^ j) q = q := by
    rcases lt_or_gt_of_ne w713276 with h | h
    · exact w286148 a b h w371967
    · exact w286148 b a h w371967.symm
  have w977972 : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : w765522 ℂ γ.1 = w738973 A := rfl
  have w571671 : (w765522 ℂ γ.1)^[j] (w738973 E₀ q) = w738973 E₀ q := by
    rw [hsub, w616426, ← w756554, ← w462571, w756554, w602861]
  have := w921349 γ.1 w977972 j hj _ w571671
  rwa [hsub] at this

theorem w422710 : w260610 := by
  intro D s l H ν 𝒬 E₀ w965514 hBf γ hγ Q hQ
  rw [w814528, w814528, w756554]
  set P := w738973 E₀ (map (Int.castRingHom ℂ) Q)
  let w409063 : Subgroup (w473129 D.n) :=
    { carrier := {g | w738973 (w964983.v930430 D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : w738973 (w964983.v930430 D g) P = P := hg
        have hh' : w738973 (w964983.v930430 D h) P = P := hh
        show w738973 (w964983.v930430 D (g * h)) P = P
        rw [w198281, w756554, hg', hh']
      one_mem' := by
        show w738973 (w964983.v930430 D 1) P = P
        rw [w119797, w201976]
      inv_mem' := fun {g} hg => by
        have hg' : w738973 (w964983.v930430 D g) P = P := hg
        show w738973 (w964983.v930430 D g⁻¹) P = P
        calc w738973 (w964983.v930430 D g⁻¹) P = w738973 (w964983.v930430 D g⁻¹) (w738973 (w964983.v930430 D g) P) := by rw [hg']
          _ = P := by rw [← w756554, ← w198281, mul_inv_cancel, w119797, w201976]                                         }
  have hle : D.w499190 3 ≤ w409063 := by
    show Subgroup.closure _ ≤ w409063
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact w251740 w965514.w739279.1 w965514.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end w592772

end w581521.w704916
