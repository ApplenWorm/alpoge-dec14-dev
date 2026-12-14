import Mathlib

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open MvPolynomial
namespace w675311.w867731
variable {k L ι : Type} [Field k]

abbrev ev {A : Type} [CommRing A] [Algebra k A] (U : ι → A) : MvPolynomial ι k →+* A := (aeval U : MvPolynomial ι k →ₐ[k] A)

theorem v284890 {A A' : Type} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A') (U : ι → A) (y : A)
    (P : Polynomial (MvPolynomial ι k)) : f (P.eval₂ (ev U) y) = P.eval₂ (ev fun i => f (U i)) (f y) := by
  have : (f : A →+* A').comp (ev U) = ev (k := k) fun i => f (U i) := RingHom.ext fun c => comp_aeval_apply U f c
  rw [← this]
  exact Polynomial.hom_eval₂ P (ev U) (f : A →+* A') y

section chain
variable {B : Type} [CommRing B] [Algebra k B] [Fintype ι] (z : ι → B) (y : B)
def w900565 (k : Type) [Field k] [Algebra k B] (x t : B) : Prop := ∃ b : ι → B, ∀ (K : Type) [CommRing K] [Algebra k K] (ψ : B →ₐ[k] K) (v : B →ₗ[k] K),
  (∀ x x', v (x * x') = ψ x * v x' + ψ x' * v x) → v x = ψ t * v y + ∑ a, ψ (b a) * v (z a)

theorem w220534 {K : Type} [CommRing K] [Algebra k K] (ψ : B →ₐ[k] K) (v : B →ₗ[k] K) (h : ∀ x x', v (x * x') = ψ x * v x' + ψ x' * v x) (c : k) :
    v (algebraMap k B c) = 0 := by
  have := h 1 1
  rw [mul_one, map_one ψ, one_mul, left_eq_add] at this
  rw [Algebra.algebraMap_eq_smul_one, map_smul, this, smul_zero]

variable {z y}
theorem w900565.add {x t x' t' : B} (h : w900565 z y k x t) (h' : w900565 z y k x' t') : w900565 z y k (x + x') (t + t') := by
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  refine ⟨b + b', fun K _ _ ψ v l => ?_⟩
  simp only [map_add, h K ψ v l, h' K ψ v l, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem w900565.mul {x t x' t' : B} (h : w900565 z y k x t) (h' : w900565 z y k x' t') : w900565 z y k (x * x') (t * x' + x * t') := by
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  refine ⟨fun a => x' * b a + x * b' a, fun K _ _ ψ v l => ?_⟩
  rw [l, h K ψ v l, h' K ψ v l]
  simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

variable (z y)
theorem w263977 (c : MvPolynomial ι k) : w900565 z y k (aeval z c) 0 := by
  classical
  induction c using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun K _ _ ψ v l => by simp [w220534 ψ v l]⟩
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have : w900565 z y k (z i) 0 := ⟨Pi.single i 1, fun K _ _ ψ v l => by simp [Pi.single_apply, apply_ite ψ]⟩
    simpa using hp.mul this

theorem v957874 (P : Polynomial (MvPolynomial ι k)) : w900565 z y k (P.eval₂ (ev z) y) (P.derivative.eval₂ (ev z) y) := by
  induction P using Polynomial.induction_on with
  | C c => simpa using w263977 z y c
  | add p q hp hq => simpa [Polynomial.eval₂_add] using hp.add hq
  | monomial n c h =>
    have : w900565 z y k y 1 := ⟨0, fun K _ _ ψ v l => by simp⟩
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C c * Polynomial.X ^ n = Q at h ⊢
    simpa [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul] using h.mul this
end chain

variable [Field L] [Algebra k L]

theorem rel [CharZero k] (U : ι → L) (y : L) (h : IsAlgebraic (Algebra.adjoin k (Set.range U)) y) :
    ∃ P : Polynomial (MvPolynomial ι k), P.eval₂ (ev U) y = 0 ∧ P.derivative.eval₂ (ev U) y ≠ 0 := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have aux : ∀ n, ∀ P : Polynomial (MvPolynomial ι k), (P.map (ev U)).natDegree = n → P.map (ev U) ≠ 0 → P.eval₂ (ev U) y = 0 →
      ∃ P : Polynomial (MvPolynomial ι k), P.eval₂ (ev U) y = 0 ∧ P.derivative.eval₂ (ev U) y ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn h0 hy
      by_cases c : P.derivative.eval₂ (ev U) y = 0
      · have d : (P.map (ev U)).natDegree ≠ 0 := fun e => h0 (by
          obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 e
          rw [Polynomial.eval₂_eq_eval_map, ← ha, Polynomial.eval_C] at hy
          rw [← ha, hy, map_zero])
        refine ih _ ?_ P.derivative rfl ?_ c
        · rw [← hn, ← Polynomial.derivative_map]
          exact Polynomial.natDegree_derivative_lt d
        · rw [← Polynomial.derivative_map]
          exact fun e => d (Polynomial.natDegree_eq_zero_of_derivative_eq_zero e)
      · exact ⟨P, hy, c⟩
  obtain ⟨Q, w828684, hQ⟩ := h
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := ev (k := k) U) (Q.map (algebraMap _ L))).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    rw [Polynomial.coeff_map]
    exact (Algebra.adjoin_range_eq_range_aeval k U).le (Q.coeff n).2)
  refine aux _ P rfl ?_ ?_
  · rw [hP]
    exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 w828684
  · rw [Polynomial.eval₂_eq_eval_map, hP, Polynomial.eval_map]
    exact hQ

variable (B : Subalgebra k L) [IsFractionRing B L]

theorem den [CharZero k] (z : ι → B) (alg : ∀ x : L, IsAlgebraic (Algebra.adjoin k (Set.range fun i => (z i : L))) x) {F : Set L} (hF : F.Finite) :
    ∃ Δ : MvPolynomial ι k, Δ ≠ 0 ∧ ∀ x ∈ F, x * (aeval z Δ : B) ∈ B := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ h => h.elim⟩
  | @insert x F _ _ ih =>
    obtain ⟨Δ, w024994, h⟩ := ih
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective B x
    obtain ⟨P, p0, p1⟩ := rel _ _ (alg s)
    letI : Algebra (MvPolynomial ι k) B := (ev z).toAlgebra
    have : IsAlgebraic (MvPolynomial ι k) s := ⟨P, by rintro rfl; simp at p1, Subtype.ext ((v284890 B.val z s P).trans p0)⟩
    obtain ⟨r, w575353, c, hc⟩ := this.exists_nonzero_dvd hs
    replace hc : aeval z r = s * c := hc
    have s0 : (s : L) ≠ 0 := fun e => nonZeroDivisors.ne_zero hs (Subtype.ext e)
    refine ⟨r * Δ, mul_ne_zero w575353 w024994, ?_⟩
    rintro x (rfl | hx)
    · have : algebraMap B L a / algebraMap B L s * (aeval z (r * Δ) : B) = (a * c * aeval z Δ : B) := by
        rw [map_mul, hc]
        change (a : L) / s * (s * c * _) = a * c * _
        field_simp
      rw [this]
      exact Subtype.prop _
    · rw [map_mul, MulMemClass.coe_mul, mul_left_comm]
      exact B.mul_mem (Subtype.prop _) (h x hx)

theorem v807956 (d : B) (d0 : d ≠ 0) : ∃ (B' : Subalgebra k L) (le : B ≤ B'), (d : L)⁻¹ ∈ B' ∧ ∀ (K : Type) [Field K] [Algebra k K] (φ : B →ₐ[k] K), φ d ≠ 0 →
    ∃ φ' : B' →ₐ[k] K, ∀ x, φ' (Subalgebra.inclusion le x) = φ x := by
  have hS := powers_le_nonZeroDivisors_of_noZeroDivisors d0
  let C := Localization.subalgebra.ofField L (Submonoid.powers d) hS
  refine ⟨C.restrictScalars k, fun x hx => C.algebraMap_mem ⟨x, hx⟩, ⟨1, d, Submonoid.mem_powers d, by simp⟩, fun K _ _ φ h => ?_⟩
  have hu : ∀ y : Submonoid.powers d, IsUnit ((φ : B →+* K) y) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow (φ : B →+* K) d n ▸ pow_ne_zero n h).isUnit
  let ψ : C →+* K := IsLocalization.lift hu
  exact ⟨{ ψ with commutes' := fun c => (IsLocalization.lift_eq (S := C) hu (algebraMap k B c)).trans (φ.commutes c) }, fun x => IsLocalization.lift_eq (S := C) hu x⟩

variable {B} in
theorem v791575 {K : Type} [Field K] [Algebra k K] {B' : Subalgebra k L} (φ : B' →ₐ[k] K) (t : B') (h : (t : L) ≠ 0) (h' : (t : L)⁻¹ ∈ B') : φ t * φ ⟨_, h'⟩ = 1 := by
  rw [← map_mul, ← map_one φ]
  exact congrArg φ (Subtype.ext (mul_inv_cancel₀ h))

theorem w146699 [Fintype ι] [DecidableEq ι] (hd : ∀ (S : Set L) (y : L), IsAlgebraic (IntermediateField.adjoin k S) y ↔ ∀ D : Derivation k L L, (∀ s ∈ S, D s = 0) → D y = 0)
    (z U : ι → L) (D : ι → Derivation k L L) (alg : ∀ x : L, IsAlgebraic (Algebra.adjoin k (Set.range z)) x) (dual : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (h : (Matrix.of fun a b => D a (U b)).det ≠ 0) (x : L) : IsAlgebraic (Algebra.adjoin k (Set.range U)) x := by
  refine IntermediateField.isAlgebraic_adjoin_iff.1 ((hd _ _).2 fun D' h' => ?_)
  have s : ∀ (t : Finset ι) x, (∑ a ∈ t, D' (z a) • D a) x = ∑ a ∈ t, D' (z a) * D a x := fun t x => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  have e : ∀ x, D' x = ∑ a, D' (z a) * D a x := fun x => by
    have := (hd _ x).1 (IntermediateField.isAlgebraic_adjoin_iff.2 (alg x)) (D' - ∑ a, D' (z a) • D a) (by
      rintro _ ⟨b, rfl⟩
      simp [s, dual])
    rwa [Derivation.sub_apply, s, sub_eq_zero] at this
  have : (fun a => D' (z a)) = 0 := Matrix.eq_zero_of_vecMul_eq_zero h (funext fun b => (e (U b)).symm.trans (h' _ ⟨b, rfl⟩))
  rw [e]
  exact Finset.sum_eq_zero fun a _ => by rw [congrFun this a, Pi.zero_apply, zero_mul]

theorem v044035 [CharZero k] [Algebra k ℂ] [Fintype ι] [DecidableEq ι] (z : ι → B) (D : ι → Derivation k L L) (g : B) (fg : B.FG)
    (tb : IsTranscendenceBasis k fun i => (z i : L)) (dual : ∀ a b, D a (z b) = if a = b then 1 else 0) {q : ℕ} (U : Fin q → ι → L) (A : Fin q → L)
    (w714672 : ∀ h (x : L), IsAlgebraic (Algebra.adjoin k (Set.range (U h))) x) (hA : ∀ h, A h * (Matrix.of fun a b => D a (U h b)).det = g) (H : Finset L) (R : ℝ)
    (hR : ∀ (B' : Subalgebra k L) (φ : B' →ₐ[k] ℂ), (H : Set L) ⊆ B' → ∃ h, ∀ x : B', ((x : L) = A h ∨ ∃ i, U h i = x) → ‖φ x‖ ≤ R) :
    ∃ (Δ : MvPolynomial ι k) (m : ℕ) (u : Fin q → ι → B) (a : Fin q → B), Δ ≠ 0 ∧
    (∀ h (w : ι → ℂ), {φ : B →ₐ[k] ℂ | φ (aeval z Δ) ≠ 0 ∧ ∀ i, φ (u h i) / φ (aeval z Δ) = w i}.encard ≤ m) ∧
    ∀ φ : B →ₐ[k] ℂ, φ (aeval z Δ) ≠ 0 →
      (∃ h, ‖φ (a h) / φ (aeval z Δ)‖ ≤ R ∧ ∀ i, ‖φ (u h i) / φ (aeval z Δ)‖ ≤ R) ∧
      ∀ (h) (v : ι → B →ₗ[k] ℂ), (∀ i x x', v i (x * x') = φ x * v i x' + φ x' * v i x) →
        φ g * (Matrix.of fun i j => v i (z j)).det = φ (a h) / φ (aeval z Δ) * (Matrix.of fun i j =>
          (v i (u h j) * φ (aeval z Δ) - φ (u h j) * v i (aeval z Δ)) / φ (aeval z Δ) ^ 2).det := by
  classical
  have alg := tb.isAlgebraic.isAlgebraic
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top B).2 fg
  choose P P0 w047994 using fun h (y : B) => rel _ _ (w714672 h y)
  choose Q w828684 w413276 using fun y : B => rel _ _ (alg y)
  obtain ⟨Δ, w024994, hΔ⟩ := den B z alg ((((H.finite_toSet.union (Set.finite_range A)).union (Set.finite_range fun p : Fin q × ι => U p.1 p.2)).union
    (Set.finite_range fun p : Fin q × s => ((P p.1 p.2).derivative.eval₂ (ev (U p.1)) (p.2 : B))⁻¹)).union
    (Set.finite_range fun y : s => ((Q y).derivative.eval₂ (ev fun i => (z i : L)) (y : B))⁻¹))
  have d0 : ((aeval z Δ : B) : L) ≠ 0 := fun e => w024994 (algebraicIndependent_iff.1 tb.1 Δ ((comp_aeval_apply z B.val Δ).symm.trans e))
  refine ⟨Δ, ∑ h, ∏ y : s, (P h y).natDegree, fun h i => ⟨_, hΔ _ (.inl (.inl (.inr ⟨(h, i), rfl⟩)))⟩, fun h => ⟨_, hΔ _ (.inl (.inl (.inl (.inr ⟨h, rfl⟩))))⟩, w024994, ?_⟩
  generalize (aeval z Δ : B) = d at hΔ d0 ⊢
  obtain ⟨B', le, w845117, ext⟩ := v807956 B d fun e => d0 (congrArg Subtype.val e)
  have mem : ∀ x : L, x * d ∈ B → x ∈ B' := fun x hx => by
    have := B'.mul_mem (le hx) w845117
    rwa [mul_inv_cancel_right₀ d0] at this
  have w972899 : ∀ (φ : B →ₐ[k] ℂ) (φ' : B' →ₐ[k] ℂ), φ d ≠ 0 → (∀ x, φ' (Subalgebra.inclusion le x) = φ x) → ∀ (x : L) (hx : x * d ∈ B), φ ⟨_, hx⟩ / φ d = φ' ⟨x, mem x hx⟩ := by
    intro φ φ' h0 h x hx
    rw [div_eq_iff h0, ← h, ← h, ← map_mul]
    rfl
  let U' : Fin q → ι → B' := fun h i => ⟨U h i, mem _ (hΔ _ (.inl (.inl (.inr ⟨(h, i), rfl⟩))))⟩
  refine ⟨fun h w => ?_, fun φ h0 => ?_⟩
  · refine (Set.encard_le_encard_of_injOn (f := fun φ (y : s) => φ y) (t := (Fintype.piFinset fun y : s => ((P h y).map (ev w)).roots.toFinset : Finset _)) ?_ ?_).trans ?_
    · rintro φ ⟨h0, hw⟩
      obtain ⟨φ', e⟩ := ext ℂ φ h0
      have w784294 : (fun i => φ' (U' h i)) = w := funext fun i => (w972899 φ φ' h0 e _ _).symm.trans (hw i)
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun y => Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨fun n => ?_, ?_⟩))
      · have t := v284890 B'.val (U' h) (Subalgebra.inclusion le y) (P h y).derivative
        have := v791575 φ' ((P h y).derivative.eval₂ (ev (U' h)) (Subalgebra.inclusion le y)) (fun n => w047994 h y (t.symm.trans n))
          (Eq.mpr (congrArg (fun x : L => x⁻¹ ∈ B') t) (mem _ (hΔ _ (.inl (.inr ⟨(h, y), rfl⟩)))))
        rw [v284890, w784294, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map, n] at this
        simp at this
      · have t : (P h y).eval₂ (ev (U' h)) (Subalgebra.inclusion le y) = 0 := Subtype.ext ((v284890 B'.val _ _ _).trans (P0 h y))
        have := congrArg φ' t
        rwa [v284890, w784294, map_zero, e, Polynomial.eval₂_eq_eval_map] at this
    · exact fun φ _ φ' _ e => AlgHom.ext_of_adjoin_eq_top hs fun y hy => congrFun e ⟨y, hy⟩
    · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Nat.cast_le]
      refine (Finset.prod_le_prod' fun y _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)).trans ?_
      exact Finset.single_le_sum (f := fun h => ∏ y : s, (P h y).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  obtain ⟨φ', e⟩ := ext ℂ φ h0
  refine ⟨?_, fun h v w573381 => ?_⟩
  · obtain ⟨h, hh⟩ := hR B' φ' fun x hx => mem x (hΔ x (.inl (.inl (.inl (.inl hx)))))
    exact ⟨h, (w972899 φ φ' h0 e _ _).symm ▸ hh _ (.inl rfl), fun i => (w972899 φ φ' h0 e _ _).symm ▸ hh _ (.inr ⟨i, rfl⟩)⟩
  have ch : ∀ x : B, ∃ c : ι → B', (∀ a, (c a : L) = D a x) ∧ ∀ i, v i x = ∑ a, v i (z a) * φ' (c a) := by
    intro x
    have hx : x ∈ Algebra.adjoin k (s : Set B) := hs ▸ trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨b, hb⟩ := v957874 z y (Q y)
      have t0 : (Q y).eval₂ (ev z) y = 0 := Subtype.ext ((v284890 B.val _ _ _).trans (w828684 y))
      have t := v284890 B.val z y (Q y).derivative
      have t1 : (((Q y).derivative.eval₂ (ev z) y : B) : L) ≠ 0 := fun n => w413276 y (t.symm.trans n)
      have t2 : (((Q y).derivative.eval₂ (ev z) y : B) : L)⁻¹ ∈ B' := Eq.mpr (congrArg (fun x : L => x⁻¹ ∈ B') t) (mem _ (hΔ _ (.inr ⟨⟨y, hy⟩, rfl⟩)))
      rw [t0] at hb
      generalize (Q y).derivative.eval₂ (ev z) y = T at hb t1 t2
      refine ⟨fun a => -(Subalgebra.inclusion le (b a) * ⟨_, t2⟩), fun a => ?_, fun i => ?_⟩
      · have := hb L B.val ((D a : L →ₗ[k] L).comp B.val.toLinearMap) fun x x' => (D a).leibniz (x : L) x'
        rw [map_zero] at this
        replace this : 0 = (T : L) * D a y + ∑ a', (b a' : L) * D a (z a') := this
        simp only [dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        change -((b a : L) * (T : L)⁻¹) = D a y
        field_simp
        linear_combination this
      · have h1 := hb ℂ φ (v i) (w573381 i)
        have h2 : φ T * φ' ⟨_, t2⟩ = 1 := e T ▸ v791575 φ' (Subalgebra.inclusion le T) t1 t2
        rw [map_zero] at h1
        have : ∑ a, v i (z a) * φ' (-(Subalgebra.inclusion le (b a) * ⟨_, t2⟩)) = -(φ' ⟨_, t2⟩ * ∑ a, φ (b a) * v i (z a)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_neg, map_mul, e]
          ring
        rw [this]
        linear_combination (-φ' ⟨_, t2⟩) * h1 - v i y * h2
    | algebraMap c => exact ⟨0, fun a => ((D a).map_algebraMap c).symm, fun i => by simp [w220534 φ (v i) (w573381 i)]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨c, a, b⟩ := hx
      obtain ⟨c', a', b'⟩ := hx'
      exact ⟨c + c', fun j => by simp [a, a'], fun i => by simp only [map_add, b, b', Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
    | mul x x' _ _ hx hx' =>
      obtain ⟨c, a, b⟩ := hx
      obtain ⟨c', a', b'⟩ := hx'
      refine ⟨fun j => Subalgebra.inclusion le x * c' j + Subalgebra.inclusion le x' * c j, fun j => by simp [a, a'], fun i => ?_⟩
      rw [w573381, b, b', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_mul, map_mul, e, e]
      ring
  choose c c1 c2 using ch
  let u : ι → B := fun j => ⟨_, hΔ _ (.inl (.inl (.inr ⟨(h, j), rfl⟩)))⟩
  let E : Matrix ι ι B' := Matrix.of fun a j => (c (u j) a - U' h j * c d a) * ⟨_, w845117⟩
  have w926895 : B'.val.mapMatrix E = Matrix.of fun a b => D a (U h b) := by
    ext a j
    change ((c (u j) a : L) - U h j * c d a) * (d : L)⁻¹ = D a (U h j)
    rw [c1, c1]
    change (D a (U h j * d) - _) * _ = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have w674330 : φ d * φ' ⟨_, w845117⟩ = 1 := e d ▸ v791575 φ' (Subalgebra.inclusion le d) d0 w845117
  have E2 : (Matrix.of fun i j => (v i (u j) * φ d - φ (u j) * v i d) / φ d ^ 2) = (Matrix.of fun i j => v i (z j)) * φ'.mapMatrix E := by
    ext i j
    have hu : φ (u j) / φ d = φ' (U' h j) := w972899 φ φ' h0 e _ _
    change (v i (u j) * φ d - φ (u j) * v i d) / φ d ^ 2 = ∑ a, v i (z a) * φ' ((c (u j) a - U' h j * c d a) * ⟨_, w845117⟩)
    rw [c2 (u j), c2 d, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_sub, map_mul, ← hu, eq_inv_of_mul_eq_one_right w674330]
    field_simp
  have w209888 : (⟨A h, mem _ (hΔ _ (.inl (.inl (.inl (.inr ⟨h, rfl⟩)))))⟩ : B') * E.det = Subalgebra.inclusion le g :=
    Subtype.ext ((congrArg (A h * ·) ((B'.val.map_det E).trans (congrArg Matrix.det w926895))).trans (hA h))
  change _ = _ * (Matrix.of fun i j => (v i (u j) * φ d - φ (u j) * v i d) / φ d ^ 2).det
  rw [E2, Matrix.det_mul, ← φ'.map_det, w972899 φ φ' h0 e, ← e, ← w209888, map_mul]
  ring
end w675311.w867731
