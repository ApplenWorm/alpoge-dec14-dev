import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.B.w561525
open MvPolynomial hiding funext
variable {σ A K R : Type} [CommRing A] [Field K] [Field R] [Algebra K R] {n c : ℕ} {V : ValuationSubring R} (D : Fin n → Derivation K R R)
def w269440 (w : R) : Fin n → R := fun a => D a w
theorem v511422 [Fintype σ] [DecidableEq σ] (φ : A →+* V) (hφ : ∀ t a, D a (φ t) = 0) {x : σ → V} (F : Fin c → MvPolynomial σ A) (κ : Fin c → σ) (hF : ∀ i, eval₂ φ x (F i) = 0)
    (u : IsUnit (eval₂ φ x (Matrix.of fun i j => pderiv (κ j) (F i)).det)) {M : Submodule V (Fin n → R)} (off : ∀ j ∉ Set.range κ, w269440 D (x j) ∈ M) (f : MvPolynomial σ A) :
    w269440 D (eval₂ φ x f : V) ∈ M := by
  have ch : ∀ f : MvPolynomial σ A, w269440 D (eval₂ φ x f : V) = ∑ j, eval₂ φ x (pderiv j f) • w269440 D (x j) := fun f => funext fun a => by
    rw [Finset.sum_apply]
    show D a (eval₂ φ x f : V) = ∑ j, (eval₂ φ x (pderiv j f) : V) * D a (x j)
    induction f using MvPolynomial.induction_on with
    | C t => simp [hφ]
    | add p q a b => simp only [eval₂_add, map_add, AddMemClass.coe_add, a, b, add_mul, Finset.sum_add_distrib]
    | mul_X p i h =>
      simp only [eval₂_mul, eval₂_X, MulMemClass.coe_mul, Derivation.leibniz, h, smul_eq_mul, eval₂_add, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [Finset.sum_eq_single i (fun j _ n => by simp [n.symm]) (by simp)]
      simp
  rw [← coe_eval₂Hom, RingHom.map_det] at u
  obtain ⟨B, hB⟩ := ((Matrix.isUnit_iff_isUnit_det _).2 u).exists_left_inv
  have i : κ.Injective := fun a b e => by_contra fun n => u.ne_zero (Matrix.det_zero_of_column_eq n fun k => by simp [e])
  have z : ∀ k, ∑ j, eval₂ φ x (pderiv (κ j) (F k)) • M.mkQ (w269440 D (x (κ j))) = 0 := fun k => by
    rw [Fintype.sum_of_injective κ i _ (fun j => M.mkQ (eval₂ φ x (pderiv j (F k)) • w269440 D (x j))) (fun j h => (Submodule.Quotient.mk_eq_zero M).2 (M.smul_mem _ (off j h)))
      fun j => (map_smul _ _ _).symm, ← map_sum, ← ch, hF]
    exact (congrArg _ (funext fun a => map_zero (D a))).trans (map_zero _)
  rw [ch]
  refine M.sum_mem fun j _ => M.smul_mem _ (by_contra fun h => ?_)
  obtain ⟨k, rfl⟩ : j ∈ Set.range κ := by_contra fun o => h (off j o)
  have e : ∑ l, B k l • ∑ j, eval₂ φ x (pderiv (κ j) (F l)) • M.mkQ (w269440 D (x (κ j))) = ∑ j, (1 : Matrix (Fin c) (Fin c) V) k j • M.mkQ (w269440 D (x (κ j))) := by
    simp only [← hB, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  simp only [z, smul_zero, Finset.sum_const_zero, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  exact h ((Submodule.Quotient.mk_eq_zero M).1 e.symm)
theorem w972899 {M : Submodule V (Fin n → R)} {a b : V} (i : (b : R)⁻¹ ∈ V) (p : w269440 D a ∈ M) (q : w269440 D b ∈ M) : w269440 D (a / b) ∈ M :=
  (funext fun k => (D k).leibniz_div a b : w269440 D (a / b) = (⟨_, i⟩ : V) ^ 2 • (b • w269440 D a - a • w269440 D b)) ▸ M.smul_mem _ (M.sub_mem (M.smul_mem _ p) (M.smul_mem _ q))
theorem bound {s u : Fin n → R} (h : ∀ i, w269440 D (u i) ∈ Submodule.span V (Set.range fun k => w269440 D (s k))) :
    V.valuation (Matrix.of fun a b => D a (u b)).det ≤ V.valuation (Matrix.of fun a b => D a (s b)).det := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun V).1 (h i)
  have e : (Matrix.of fun a b => D a (u b)) = (Matrix.of fun a b => D a (s b)) * V.subtype.mapMatrix (Matrix.of fun k i => t i k) := Matrix.ext fun a b => by
    rw [Matrix.mul_apply]
    exact (congrFun (ht b) a).symm.trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _))
  exact (V.valuation_le_iff _ _).2 ⟨_, by rw [e, Matrix.det_mul, ← RingHom.map_det]; exact mul_comm _ _⟩
theorem w667647 [IsDiscreteValuationRing V] {p : K} (p1 : V.valuation (algebraMap K R p) < 1) (p0 : p ≠ 0) {y : Fin n → R} (du : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    ∃ u : Fin n → R, (∀ i, u i ∈ V) ∧ (Matrix.of fun a b => D a (u b)).det ≠ 0 := by
  have k : ∀ w : R, ∃ k : ℕ, p ^ k • w ∈ V := fun w => by
    obtain ⟨a, b, h, rfl⟩ := IsFractionRing.div_surjective V w
    obtain ⟨q, e⟩ : ∃ q : V, algebraMap K R p = q := ⟨⟨_, (V.valuation_le_one_iff _).1 p1.le⟩, rfl⟩
    have w277002 := nonZeroDivisors.ne_zero h
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible V
    obtain ⟨k, s⟩ := IsDiscreteValuationRing.associated_pow_irreducible w277002 ir
    obtain ⟨t, ht⟩ := s.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (ir.maximalIdeal_eq.le ((V.valuation_lt_one_iff q).2 (e ▸ p1)))) k)
    refine ⟨k, ?_⟩
    rw [Algebra.smul_def, map_pow, e, show (q : R) ^ k = b * t from congrArg Subtype.val ht, mul_right_comm]
    exact mul_mem ((mul_div_cancel₀ (a : R) fun z => w277002 (Subtype.ext z)).symm ▸ a.2 : (b : R) * (a / b) ∈ V) t.2
  choose k hk using fun i => k (y i)
  refine ⟨_, hk, ?_⟩
  rw [show (Matrix.of fun a b => D a (p ^ k b • y b)) = Matrix.diagonal fun b => algebraMap K R (p ^ k b) from Matrix.ext fun a b => by
    by_cases e : a = b <;> simp [du, e, Algebra.smul_def], Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => (map_ne_zero _).2 (pow_ne_zero _ p0)
theorem w225675 (B : Subalgebra K R) [IsFractionRing B R] [IsIntegrallyClosed B] {δ q : R} (m : δ ∈ B) (δ0 : δ ≠ 0) (h : ∀ O : ValuationSubring R, (∀ w ∈ B, w ∈ O) → δ⁻¹ ∈ O → q ∈ O) :
    ∃ s : ℕ, δ ^ s * q ∈ B := by
  have le : Submonoid.powers (⟨δ, m⟩ : B) ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors fun z => δ0 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, _, ⟨s, rfl⟩, rfl⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨O, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h O (fun w e => a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : B))) (a ⟨1, _, Submonoid.mem_powers _, (one_mul _).symm⟩))
  refine ⟨s, ?_⟩
  show δ ^ s * ((a : R) * (δ ^ s)⁻¹) ∈ B
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero s δ0), mul_one]
  exact a.2
theorem v193183 {T : Set R} {p w : R} (p0 : p ≠ 0) (p1 : V.valuation p < 1) (m : w ∈ V) (st : ∀ t ∈ T, V.valuation t < 1 → ∃ t' ∈ T, t = p * t') (k : ℕ) : p ^ k * w ∈ T → w ∈ T := by
  induction k with
  | zero => exact fun h => by rwa [pow_zero, one_mul] at h
  | succ k ih =>
    intro h
    rw [pow_succ', mul_assoc] at h
    obtain ⟨t, a, e⟩ := st _ h (((V.valuation_le_iff _ _).2 ⟨⟨_, mul_mem (pow_mem ((V.valuation_le_one_iff _).1 p1.le) k) m⟩, mul_comm _ _⟩).trans_lt p1)
    exact ih (mul_left_cancel₀ p0 e ▸ a)
theorem w641148 [Fintype σ] [Nonempty σ] (O : ValuationSubring R) {x : σ → R} (n0 : ∀ i, x i ≠ 0) : ∃ l, ∀ j, x j / x l ∈ O := by
  obtain ⟨l, h⟩ := Finite.exists_max fun i => O.valuation (x i)
  refine ⟨l, fun j => ?_⟩
  obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 (h j)
  rw [← e, mul_div_cancel_right₀ _ (n0 l)]
  exact a.2
theorem w620623 (ψ : A →+* R) (hψ : ∀ t, ψ t ∈ V) {z : σ → R} (hz : ∀ j, z j ∈ V) :
    ∃ (φ : A →+* V) (x : σ → V), (∀ t, (φ t : R) = ψ t) ∧ (∀ j, (x j : R) = z j) ∧ ∀ f, ((eval₂ φ x f : V) : R) = eval₂ ψ z f :=
  ⟨ψ.codRestrict V hψ, fun j => ⟨z j, hz j⟩, fun _ => rfl, fun _ => rfl, eval₂_comp_left V.subtype _ _⟩
theorem w307190 [Fintype σ] [DecidableEq σ] (ψ : A →+* R) (hψ : ∀ t, ψ t ∈ V) (kl : ∀ t a, D a (ψ t) = 0) {z : σ → R} (hz : ∀ j, z j ∈ V) (F : Fin c → MvPolynomial σ A) (κ : Fin c → σ)
    (hF : ∀ i, eval₂ ψ z (F i) = 0) (u : V.valuation (eval₂ ψ z (Matrix.of fun i j => pderiv (κ j) (F i)).det) = 1) {M : Submodule V (Fin n → R)} (off : ∀ j ∉ Set.range κ, w269440 D (z j) ∈ M)
    (f : MvPolynomial σ A) : w269440 D (eval₂ ψ z f) ∈ M := by
  obtain ⟨φ, x, a, b, e⟩ := w620623 ψ hψ hz
  simp only [← a, ← b, ← e] at kl hF u off ⊢
  exact v511422 D φ kl F κ (fun i => Subtype.ext (hF i)) ((V.valuation_eq_one_iff _).2 u) off f
theorem w575453 (ψ : A →+* R) {z : σ → R} {l : σ} (o : z l = 1) (t : MvPolynomial σ A) : ∃ (f : MvPolynomial σ A) (k : ℕ), f.IsHomogeneous k ∧ eval₂ ψ z f = eval₂ ψ z t := by
  induction t using MvPolynomial.induction_on with
  | C a => exact ⟨_, 0, isHomogeneous_C _ a, rfl⟩
  | add p q a b =>
    obtain ⟨f, k, h, e⟩ := a
    obtain ⟨f', k', h', e'⟩ := b
    exact ⟨f * X l ^ k' + X l ^ k * f', _, (h.mul (isHomogeneous_X_pow l k')).add ((isHomogeneous_X_pow l k).mul h'), by simp [o, e, e']⟩
  | mul_X p i a =>
    obtain ⟨f, k, h, e⟩ := a
    exact ⟨f * X i, _, h.mul (isHomogeneous_X _ i), by simp [e]⟩
theorem w095216 {g ρ : R} (h : ρ ≠ 0) (m : ℕ) : V.valuation g ≤ V.valuation ρ ^ m ↔ g / ρ ^ m ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h)) m)]
theorem w884068 {δ : R} : V.valuation δ = 1 ↔ δ ≠ 0 ∧ δ ∈ V ∧ δ⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun h => h.2.1.antisymm ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h.1))).1 h.2.2)⟩
variable {O : ValuationSubring K} [IsDiscreteValuationRing O] {π : O} (ir : Irreducible π)
include ir
theorem w965010 (t : K) : ∃ (k : ℕ) (a : O), algebraMap K R π ^ k * algebraMap K R t = algebraMap K R a := by
  obtain ⟨a, b, h, rfl⟩ := IsFractionRing.div_surjective O t
  obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero h) ir
  refine ⟨k, a * u, by
    rw [← map_pow, ← map_mul, ← show (b : K) * (u : O) = (π : K) ^ k from congrArg Subtype.val e, mul_right_comm]
    exact congrArg (fun y : K => algebraMap K R (y * (u : O))) (mul_div_cancel₀ (a : K) fun z => nonZeroDivisors.ne_zero h (Subtype.ext z))⟩
theorem w700363 (h : ∀ c ∈ O, algebraMap K R c ∈ V) (i : (algebraMap K R π)⁻¹ ∈ V) (t : K) : algebraMap K R t ∈ V := by
  obtain ⟨k, a, e⟩ := w965010 (R := R) ir t
  rw [← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z))), ← inv_pow] at e
  exact e ▸ mul_mem (pow_mem i k) (h a a.2)
theorem den {T : Subring R} (h : ∀ c : O, algebraMap K R c ∈ T) {S : Set R} (s : S ⊆ T) {w : R} (m : w ∈ Algebra.adjoin K S) : ∃ k : ℕ, algebraMap K R π ^ k * w ∈ T := by
  induction m using Algebra.adjoin_induction with
  | mem w a => exact ⟨0, mul_mem (pow_mem (h π) 0) (s a)⟩
  | algebraMap t => exact (w965010 ir t).imp fun k a => a.elim fun a e => e ▸ h a
  | add v w _ _ a b =>
    obtain ⟨k, a⟩ := a
    obtain ⟨l, b⟩ := b
    refine ⟨k + l, ?_⟩
    convert add_mem (mul_mem (pow_mem (h π) l) a) (mul_mem (pow_mem (h π) k) b) using 1
    ring
  | mul v w _ _ a b =>
    obtain ⟨k, a⟩ := a
    obtain ⟨l, b⟩ := b
    exact ⟨k + l, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem a b⟩
end w675311.B.w561525
