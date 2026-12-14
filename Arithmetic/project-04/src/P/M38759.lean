import Mathlib
set_option autoImplicit false

namespace w740347.w196953.J
open Polynomial IntermediateField
noncomputable section
variable {k K L σ Γ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation L Γ} {θ : Derivation k L L}
theorem w836126 {M : Type} [AddCommGroup M] [Module K M] [Module k M] (d : Derivation k K M) (s : Set K)
    [Algebra.IsSeparable (adjoin k s) K] (h : ∀ a ∈ s, d a = 0) (a : K) : d a = 0 := by
  have e : ∀ a ∈ adjoin k s, d a = 0 := fun a m => by
    induction m using adjoin_induction with
    | mem x m => exact h x m
    | algebraMap x => exact d.map_algebraMap x
    | add x y _ _ p q => rw [map_add, p, q, add_zero]
    | inv x _ p => rw [d.leibniz_inv, p, smul_zero]
    | mul x y _ _ p q => rw [d.leibniz, p, q, smul_zero, smul_zero, add_zero]
  have f : ∀ P : (adjoin k s)[X], d (aeval a P) = aeval a P.derivative • d a := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q u v => simp only [map_add, u, v, add_smul]
    | monomial n c => rw [derivative_monomial, aeval_monomial, aeval_monomial, d.leibniz, d.leibniz_pow,
        show d (algebraMap _ K c) = 0 from e _ c.2, smul_zero, add_zero, map_mul, map_natCast, mul_assoc, mul_smul, mul_smul,
        Nat.cast_smul_eq_nsmul]
  have := f (minpoly _ a)
  rw [minpoly.aeval, map_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left
    (Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable _ a) (minpoly.aeval _ a))
theorem w463765 [Algebra K L] [IsScalarTower k K L] [Algebra.IsSeparable K L] (d : Derivation k K K) :
    ∃ d' : Derivation k L L, ∀ a, d' (algebraMap K L a) = algebraMap K L (d a) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  have b := KaehlerDifferential.isBaseChange_of_formallyEtale k K L
  refine ⟨(b.lift (Algebra.linearMap K L ∘ₗ d.liftKaehlerDifferential)).compDer (KaehlerDifferential.D k L), fun a => ?_⟩
  show b.lift _ (KaehlerDifferential.D k L (algebraMap K L a)) = _
  rw [← KaehlerDifferential.map_D k k K L, b.lift_eq]
  simp
theorem w296199 {A : Type} [CommRing A] [IsLocalRing A] (f : A →+* L) :
    ∃ O : ValuationSubring L, (∀ x, O.valuation (f x) ≤ 1) ∧ ∀ x, ¬IsUnit x → O.valuation (f x) < 1 := by
  obtain ⟨O, h, l⟩ := IsLocalRing.exists_factor_valuationRing f
  exact ⟨O, fun x => (O.valuation_le_one_iff _).2 (h x), fun x n => (O.valuation_le_one ⟨_, h x⟩).lt_of_ne fun e =>
    n (l.1 x ((O.valuation_eq_one_iff ⟨_, h x⟩).2 e))⟩
theorem w451013 (f : K →+* L) (w : Valuation K Γ) : ∃ O : ValuationSubring L, (O.valuation.comap f).IsEquiv w := by
  obtain ⟨O, h, l⟩ := w296199 (f.comp w.valuationSubring.subtype)
  refine ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} => ⟨fun p => not_lt.1 fun q => ?_, fun p => h ⟨x, p⟩⟩⟩
  have r : w x⁻¹ < 1 := (map_inv₀ w x).trans_lt (inv_lt_one_of_one_lt₀ q)
  have := l ⟨x⁻¹, r.le⟩ fun u => r.ne ((Valuation.valuationSubring.integers w).one_of_isUnit u)
  have x0 : x ≠ 0 := fun e => by simp [e] at q
  exact ((Valuation.one_lt_val_iff (O.valuation.comap f) x0).2 this).not_ge p
variable (k) in
def TM : Prop := ∀ (L Γ K : Type) [Field L] [Algebra k L] [IsAlgClosed L] [LinearOrderedCommGroupWithZero Γ] [Field K] [Algebra K L]
  (v : Valuation L Γ) (θ : Derivation k L L), (∀ c, v (algebraMap k L c) ≤ 1) →
    (∀ a, v (θ (algebraMap K L a) / algebraMap K L a) ≤ 1) → ∀ c, IsAlgebraic K c → v (θ c / c) ≤ 1
theorem w783424 {c : L} : v (θ c / c) ≤ 1 ↔ v (θ c) ≤ v c := by
  by_cases z : c = 0
  · simp [z]
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 z))]
theorem w047662 {a b : L} (p : v (θ a) ≤ v a) (q : v (θ b) ≤ v b) : v (θ (a * b)) ≤ v (a * b) := by
  rw [θ.leibniz, map_mul]
  exact v.map_add_le ((map_mul v _ _).trans_le (mul_le_mul_right q _)) ((map_mul v _ _).trans_le
    ((mul_le_mul_right p _).trans_eq (mul_comm _ _)))
theorem strict [CharZero k] (o : ∀ c, v (algebraMap k L c) ≤ 1) (s : ∀ c, v (θ c) ≤ v c) {z : L} (m : v z ≤ 1) (Q : L[X])
    (h : ∀ i, v (Q.coeff i) ≤ 1 ∧ v (θ (Q.coeff i)) < 1) (u : ∃ i, 1 ≤ v (Q.coeff i)) (r : v (Q.eval z) < 1) : v (θ z) < 1 := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with | _ n ih => ?_
  have n1 : ∀ i : ℕ, v ((i : L) + 1) = 1 := fun i => by
    have a := o (i + 1)
    have b := o (i + 1)⁻¹
    have c := (map_ne_zero (algebraMap k L)).2 (Nat.cast_add_one_ne_zero (R := k) i)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 c))] at b
    simpa using a.antisymm b
  have l : ∀ i a, v a < 1 → v (a * z ^ i) < 1 := fun i a p => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' (pow_le_one' m i)).trans_lt p
  have e : θ (Q.eval z) - Q.sum (fun i a => θ a * z ^ i) = Q.derivative.eval z * θ z := by
    rw [derivative_eval, eval_eq_sum]
    simp only [Polynomial.sum, map_sum, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Derivation.leibniz,
      Derivation.leibniz_pow, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have f : v (Q.derivative.eval z) * v (θ z) < 1 := by
    rw [← map_mul, ← e]
    exact v.map_sub_lt ((s _).trans_lt r) (v.map_sum_lt one_ne_zero fun i _ => l _ _ (h i).2)
  rcases le_or_gt 1 (v (Q.derivative.eval z)) with p | p
  · exact (le_mul_of_one_le_left' p).trans_lt f
  have c : ∀ i, v (Q.derivative.coeff i) = v (Q.coeff (i + 1)) := fun i => by rw [coeff_derivative, map_mul, n1, mul_one]
  have u' : ∃ i, 1 ≤ v (Q.derivative.coeff i) := by
    by_contra! t
    obtain ⟨_ | i, u⟩ := u
    · rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one] at r
      have := v.map_sub_lt r (v.map_sum_lt (s := .range Q.natDegree) one_ne_zero fun i _ => l (i + 1) _ (c i ▸ t i))
      rw [add_sub_cancel_left] at this
      exact this.not_ge u
    · exact (c i ▸ t i).not_ge u
  refine ih _ (hn ▸ natDegree_derivative_lt fun d => ?_) _ (fun i => ⟨c i ▸ (h _).1, ?_⟩) u' p rfl
  · simpa [coeff_derivative, n1] using (h _).2
  · simp [derivative_of_natDegree_zero d] at u'
variable [Fintype σ] [DecidableEq σ]
def w707046 (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
section
variable {z : σ → K} {D : σ → Derivation k K K} (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
  [Algebra.IsSeparable (adjoin k (Set.range z)) K] (j : K →ₐ[k] L)
include du
theorem v113546 (θ : Derivation k L L) (h : K) : θ (j h) = ∑ b, θ (j (z b)) * j (D b h) := by
  letI := j.toRingHom.toAlgebra
  refine sub_eq_zero.1 (w836126 (Derivation.mk' (R := k) (A := K) (M := L) ⟨⟨fun h => θ (j h) - ∑ b, θ (j (z b)) * j (D b h),
    fun a b => ?_⟩, fun a b => ?_⟩ fun a b => ?_) (Set.range z) ?_ h)
  · simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  · simp [smul_sub, Finset.smul_sum]
  · show θ (j (a * b)) - ∑ c, _ * j (D c (a * b)) = j a * (θ (j b) - ∑ c, _ * j (D c b)) + j b * (θ (j a) - ∑ c, _ * j (D c a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
      mul_left_comm]
    ring
  · rintro _ ⟨b, rfl⟩
    show θ (j (z b)) - ∑ c, _ * j (D c (z b)) = 0
    simp [du, apply_ite j]
theorem w375084 (θ : σ → Derivation k L L) (h : σ → K) : w707046 θ (j ∘ h) = w707046 θ (j ∘ z) * j (w707046 D h) := by
  rw [w707046, w707046, w707046, AlgHom.map_det, ← Matrix.det_mul]
  exact congrArg _ (Matrix.ext fun a b => v113546 du j _ _)
end
variable {D : σ → Derivation k L L}
structure w879484 (v : Valuation L Γ) (D : σ → Derivation k L L) (w : L) (P : Γ → Prop) : Prop where
  w807418 : ∀ {u u'}, u' ≤ u → P u → P u'
  lt : ∀ u < 1, P u
  le : ∀ z, v (w707046 D z * w) ≤ ∏ j, v (z j)
  st : ∀ z : σ → L, (∀ j, v (z j) ≤ 1) → P (v (w707046 D z * w))
theorem w597286 (z : σ → L) {γ : Γ} (h : ∀ τ : Equiv.Perm σ, ∏ b, v (D (τ b) (z b)) ≤ γ) : v (w707046 D z) ≤ γ := by
  rw [w707046, Matrix.det_apply']
  refine v.map_sum_le fun τ _ => ?_
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left' (intCast_mem v.valuationSubring _)).trans (h τ)
theorem w780167 (s : ∀ a c, v (D a c) ≤ v c) : w879484 v D 1 (· ≤ 1) := by
  have e : ∀ z, v (w707046 D z * 1) ≤ ∏ j, v (z j) := fun z => (mul_one (w707046 D z)).symm ▸ w597286 z fun _ => Finset.prod_le_prod' fun _ _ => s _ _
  exact ⟨le_trans, fun _ => le_of_lt, e, fun z h => (e z).trans (Finset.prod_le_one' fun _ _ => h _)⟩
section
variable (K) {A : Type} [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L] (tm : TM k) (o : ∀ c, v (algebraMap k L c) ≤ 1)
include K tm o
omit [Algebra k K]
omit [Fintype σ] [DecidableEq σ] in
theorem small (h : ∀ a, v (θ (algebraMap A L a)) ≤ v (algebraMap A L a)) (c : L) : v (θ c) ≤ v c := by
  refine w783424.1 (tm L Γ K v θ o (fun f => w783424.2 ?_) c (Algebra.IsAlgebraic.isAlgebraic c))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) f
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_eq_mul_inv]
  refine w047662 (h a) (w783424.1 (Eq.trans_le ?_ (w783424.2 (h b))))
  rw [← v.map_neg, θ.leibniz_inv, smul_eq_mul]
  congr 1
  by_cases z : algebraMap A L b = 0
  · simp [z]
  · field_simp
theorem w996072 [CharZero k] [WfDvdMonoid A] {π : A} (n : ¬IsUnit π) (p : v (algebraMap A L π) < 1)
    (u : ∀ a, ¬π ∣ a → v (algebraMap A L a) = 1) (h : ∀ b a, v (D b (algebraMap A L a)) ≤ 1) {i : σ}
    (t : v (D i (algebraMap A L π)) = 1) : w879484 v D (algebraMap A L π) (· < 1) := by
  have ind : ∀ q : L → Prop, q 0 → q (algebraMap A L π) → (∀ a b, q a → q b → q (a * b)) →
      (∀ a, v (algebraMap A L a) = 1 → q (algebraMap A L a)) → ∀ a, q (algebraMap A L a) := fun q q0 w087246 w105579 w358612 a => by
    by_cases z : a = 0
    · rwa [z, map_zero]
    obtain ⟨m, a, d, rfl⟩ := WfDvdMonoid.max_power_factor' z n
    clear z
    induction m with
    | zero => rw [pow_zero, one_mul]; exact w358612 a (u a d)
    | succ m ih => rw [pow_succ', mul_assoc, map_mul]; exact w105579 _ _ w087246 ih
  have t0 : D i (algebraMap A L π) ≠ 0 := v.ne_zero_iff.1 (t.trans_ne one_ne_zero)
  let c b := if b = i then algebraMap A L π else 1
  let e b := if b = i then 0 else -(D b (algebraMap A L π) / D i (algebraMap A L π))
  let θ b := c b • (D b + e b • D i)
  have e1 : ∀ z, w707046 θ z * 1 = w707046 D z * algebraMap A L π := fun z => by
    refine (mul_one _).trans ((Matrix.det_mul_column c (.of fun a b => D a (z b) + e a * D i (z b))).trans ?_)
    exact (mul_comm _ _).trans (congrArg₂ _ (Matrix.det_eq_of_forall_row_eq_smul_add_const e i (by simp [e]) fun _ _ => rfl) (by simp [c]))
  have e2 : ∀ a, v (θ i a) = v (algebraMap A L π) * v (D i a) := fun a => by simp [θ, c, e, -algebraMap_smul]
  have w694113 : ∀ a, v (θ i (algebraMap A L a)) < 1 := fun a => (e2 _).trans_lt ((mul_le_of_le_one_right' (h _ _)).trans_lt p)
  have s : ∀ b a, v (θ b a) ≤ v a := fun b => small K tm o (ind (fun a => v (θ b a) ≤ v a) (by simp) (by
      by_cases q : b = i
      · rw [q, e2, t, mul_one]
      · simp [θ, c, e, q, t0]) (fun _ _ => w047662) fun a r => by
    rw [r]
    by_cases q : b = i
    · exact q ▸ (w694113 a).le
    · simp only [θ, c, e, q, if_false, one_smul]
      exact v.map_add_le (h _ _) (by simpa [t] using mul_le_one' (h _ _) (h _ _)))
  have l := ind (v · ≤ 1) (by simp) p.le (fun _ _ a b => (map_mul v _ _).trans_le (mul_le_one' a b)) fun _ => le_of_eq
  have r : ∀ z, v z ≤ 1 → v (θ i z) < 1 := fun z m => by
    obtain ⟨Q, w828684, q⟩ := (IsFractionRing.isAlgebraic_iff A K L).2 (Algebra.IsAlgebraic.isAlgebraic z)
    obtain ⟨_, Q, d, rfl⟩ := WfDvdMonoid.max_power_factor' w828684 (mt isUnit_C.1 n)
    rw [map_mul, map_pow, aeval_C, mul_eq_zero, or_iff_right (pow_ne_zero _ fun z => t0 (by rw [z, map_zero]))] at q
    obtain ⟨a, d⟩ := not_forall.1 (mt (C_dvd_iff_dvd_coeff _ _).2 d)
    exact strict o (s i) m (Q.map (algebraMap A L)) (fun a => by rw [coeff_map]; exact ⟨l _, w694113 _⟩)
      ⟨a, by rw [coeff_map, u _ d]⟩ (by simp [q])
  refine ⟨LE.le.trans_lt, fun _ => id, fun z => e1 z ▸ (w780167 s).le z, fun z m => ?_⟩
  obtain ⟨b, -, q⟩ := Finset.univ.exists_max_image (fun b => v (θ i (z b))) ⟨i, Finset.mem_univ _⟩
  rw [← e1, mul_one]
  refine (w597286 z fun τ => ?_).trans_lt (r _ (m b))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (τ.symm i)), τ.apply_symm_apply]
  exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (s _ _).trans (m _))).trans (q _ (Finset.mem_univ _))
end
theorem w269321 [Algebra K L] {D₀ : σ → Derivation k K K} (h : ∀ b a, D b (algebraMap K L a) = algebraMap K L (D₀ b a)) (z : σ → K) :
    w707046 D (algebraMap K L ∘ z) = algebraMap K L (w707046 D₀ z) :=
  (congrArg _ (Matrix.ext fun _ _ => h _ _)).trans (RingHom.map_det _ _).symm
theorem w448361 [CharZero k] (tm : TM k) (w : Valuation K Γ) {u : σ → K} {D : σ → Derivation k K K}
    (du : ∀ a b, D a (u b) = if a = b then 1 else 0) (ind : AlgebraicIndependent k u)
    [Algebra.IsAlgebraic (adjoin k (Set.range u)) K] (o : ∀ c, w (algebraMap k K c) ≤ 1) {i : σ} (p : w (u i) < 1)
    (q : ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → w (MvPolynomial.aeval (fun j => u j.1) P) = 1) (z : σ → K) :
    w (w707046 D z * u i) ≤ ∏ j, w (z j) ∧ ((∀ j, w (z j) ≤ 1) → w (w707046 D z * u i) < 1) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L := AlgebraicClosure K
  let F := adjoin k (Set.range u)
  let A := MvPolynomial σ k
  choose D' hD using fun b => w463765 (L := L) (D b)
  obtain ⟨O, e⟩ := w451013 (algebraMap K L) w
  letI : Algebra A F := (MvPolynomial.aeval fun j => (⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : F)).toRingHom.toAlgebra
  have a1 : ∀ P, (algebraMap A F P : K) = MvPolynomial.aeval u P := fun P => MvPolynomial.comp_aeval_apply _ F.val P
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => ind (by rw [← a1, h, a1])
  have := IsFractionRing.of_field A F fun f => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff _ _ _).1 f.2
    exact ⟨a, b, Subtype.ext (by rw [h, ← a1, ← a1]; rfl)⟩
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq fun _ => rfl
  have := Algebra.IsAlgebraic.trans F K L
  have a2 : ∀ P, algebraMap A L P = algebraMap K L (MvPolynomial.aeval u P) := fun P => by rw [← a1]; rfl
  have w747348 : ∀ j, w (u j) ≤ 1 := fun j => by
    by_cases h : j = i
    · exact h ▸ p.le
    · simpa using (q (.X ⟨j, h⟩) (MvPolynomial.X_ne_zero _)).le
  have w583709 : ∀ P : A, w (MvPolynomial.aeval u P) ≤ 1 ∧ ∀ b, w (D b (MvPolynomial.aeval u P)) ≤ 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simpa using o a
    | add a b s t => simp only [map_add]; exact ⟨w.map_add_le s.1 t.1, fun b => w.map_add_le (s.2 b) (t.2 b)⟩
    | mul_X a j s =>
      simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, du]
      exact ⟨mul_le_one' s.1 (w747348 j), fun b => w.map_add_le (by split_ifs <;> simp [s.1])
        ((map_mul w _ _).trans_le (mul_le_one' (w747348 j) (s.2 b)))⟩
  have w462446 : ∀ P : A, ∃ (P₀ : MvPolynomial {j // j ≠ i} k) (P₁ : A), P = P₀.rename Subtype.val + .X i * P₁ := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨.C a, 0, by simp⟩
    | add a b s t =>
      obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro s t
      exact ⟨a + b, a' + b', by rw [map_add]; ring⟩
    | mul_X a j s =>
      by_cases h : j = i
      · exact ⟨0, a, by rw [h, map_zero]; ring⟩
      obtain ⟨a, a', rfl⟩ := s
      exact ⟨a * .X ⟨j, h⟩, a' * .X j, by rw [map_mul, MvPolynomial.rename_X]; ring⟩
  have T := w996072 F (A := A) (D := D') (v := O.valuation) tm (fun c => e.le_one_iff_le_one.2 (o c)) (π := .X i) (i := i)
    (fun h => (h.map MvPolynomial.constantCoeff).ne_zero (MvPolynomial.constantCoeff_X _ _)) (a2 _ ▸ e.lt_one_iff_lt_one.2 (by simpa using p)) (fun P d => by
      obtain ⟨a, a', rfl⟩ := w462446 P
      have := q a fun z => d (by simp [z])
      rw [a2]
      refine e.eq_one_iff_eq_one.2 ?_
      rw [map_add, MvPolynomial.aeval_rename, ← this]
      refine w.map_add_eq_of_lt_left (LT.lt.trans_eq ?_ this.symm)
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact (mul_le_of_le_one_right' (w583709 _).1).trans_lt p)
    (fun b P => by rw [a2, hD]; exact e.le_one_iff_le_one.2 ((w583709 P).2 b)) (by simp [a2, hD, A, du])
  have c1 := T.le (algebraMap K L ∘ z)
  have c2 := T.st (algebraMap K L ∘ z)
  rw [w269321 hD, a2, MvPolynomial.aeval_X, ← map_mul] at c1 c2
  refine ⟨?_, fun h => e.lt_one_iff_lt_one.1 (c2 fun j => e.le_one_iff_le_one.2 (h j))⟩
  rw [← map_prod]
  exact (e _ _).1 (c1.trans_eq (map_prod (O.valuation.comap (algebraMap K L)) z _).symm)
section
open Submodule
variable {Ω R ι : Type} [Field Ω] [Field R] [Algebra Ω K] [Algebra Ω R] [Algebra Ω L] [Fintype ι]
theorem w888166 [CharZero K] [IsAlgClosed L] (α : K →ₐ[Ω] R) (j : K →ₐ[Ω] L) (S : Submodule Ω L) (g : R)
    (h : ∀ j' : R →ₐ[Ω] L, (∀ a, j' (α a) = j a) → j' g ∈ S) : j (letI := (α : K →+* R).toAlgebra; Algebra.trace K R g) ∈ S := by
  letI := (α : K →+* R).toAlgebra
  letI := (j : K →+* L).toAlgebra
  by_cases f : Module.Finite K R
  · refine (trace_eq_sum_embeddings L (K := K) (x := g)).symm ▸ (?_ : ∑ s : R →ₐ[K] L, s g ∈ S)
    exact sum_mem fun s _ => h ⟨s, fun c => α.commutes c ▸ (s.commutes _).trans (j.commutes c)⟩ s.commutes
  · rw [Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => f (.of_basis b), LinearMap.zero_apply, map_zero]
    exact zero_mem _
variable (o : ∀ c, v (algebraMap Ω L c) ≤ 1) {j : R →ₐ[Ω] L} {γ γ' : Γ} {U U' : Submodule Ω R} {x : ι → R} {w : L} {P : Γ → Prop}
def w488775 (j : R →ₐ[Ω] L) (γ : Γ) : Submodule Ω R where
  carrier := {g | v (j g) ≤ γ}
  add_mem' a b := (congrArg v (map_add j _ _)).trans_le (v.map_add_le a b)
  zero_mem' := by simp
  smul_mem' c g h := by simpa [Algebra.smul_def] using mul_le_mul' (o c) h
def w944199 (v : Valuation L Γ) (j : R →ₐ[Ω] L) (x : ι → R) : Γ := Finset.univ.sup fun i => v (j (x i))
theorem w570576 : span Ω (Set.range x) ≤ w488775 o j (w944199 v j x) :=
  span_le.2 (Set.range_subset_iff.2 fun i => Finset.le_sup (f := fun i => v (j (x i))) (Finset.mem_univ i))
def w879484.v121055 (T : w879484 v D w P) (c : L) (γ : Γ) : Submodule Ω L where
  carrier := {g | P (v (g * c) * γ⁻¹)}
  add_mem' a b := by
    rw [Set.mem_setOf, add_mul]
    exact (v.map_add' _ _).elim (fun h => T.w807418 (mul_le_mul_left h _) a) fun h => T.w807418 (mul_le_mul_left h _) b
  zero_mem' := T.lt _ (by simp)
  smul_mem' c g := T.w807418 (mul_le_mul_left (by rw [smul_mul_assoc, Algebra.smul_def, map_mul]; exact mul_le_of_le_one_left' (o c)) _)
def w879484.B (T : w879484 v D w P) (x : ι → R) (z : σ → R) (a : ℕ) : Submodule Ω R :=
  ⨅ j : R →ₐ[Ω] L, (T.v121055 o (w707046 D (j ∘ z) * w) (w944199 v j x ^ a)).comap j.toLinearMap
variable {o}
theorem w267958 (h : U ≤ w488775 o j γ) (h' : U' ≤ w488775 o j γ') : U * U' ≤ w488775 o j (γ * γ') := mul_le.2 fun _ p _ q =>
  ((congrArg v (map_mul j _ _)).trans (map_mul v _ _)).trans_le (mul_le_mul' (h p) (h' q))
theorem w788416 (h : U ≤ w488775 o j γ) (n : ℕ) : U ^ n ≤ w488775 o j (γ ^ n) := by
  induction n with
  | zero => exact (pow_zero _).trans_le (one_le.2 (show v (j 1) ≤ _ by simp))
  | succ n ih => rw [pow_succ, _root_.pow_succ]; exact w267958 ih h
variable (T : w879484 v D w P) (x1 : 1 ∈ span Ω (Set.range x)) {z : σ → R} {a : ℕ}
theorem w879484.v509008 {c g c' g' : L} (h : g ∈ T.v121055 o c γ) (p : 0 < γ) (p' : 0 < γ') (l : v (g' * c') * γ ≤ v (g * c) * γ') :
    g' ∈ T.v121055 o c' γ' := T.w807418 (by rwa [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ p' p]) h
include x1
variable (o) in
include o in
theorem w712349 : 1 ≤ w944199 v j x := by simpa using show v (j 1) ≤ _ from w570576 o x1
theorem w879484.mul (i : ℕ) : span Ω (Set.range x) ^ i * T.B o x z a ≤ T.B o x z (i + a) := mul_le.2 fun g p g' q =>
  (mem_iInf _).2 fun j => have s := zero_lt_one.trans_le (w712349 o (j := j) x1)
  T.v509008 (o := o) ((mem_iInf _).1 q j) (pow_pos s _) (pow_pos s _) (by
    show v (j _ * _) * _ ≤ v (j _ * _) * _
    rw [map_mul j, mul_assoc, map_mul, pow_add, mul_assoc]
    exact (mul_le_mul_left (w788416 (w570576 o (j := j)) i p) _).trans_eq (mul_left_comm _ _ _))
theorem w879484.v122109 (h : ∀ b, z b ∈ span Ω (Set.range x)) (h' : ∏ b, z b ∈ span Ω (Set.range x) ^ a) : 1 ∈ T.B o x z (a + 1) :=
  (mem_iInf _).2 fun j => by
    show P (v (j 1 * _) * _)
    rw [map_one, one_mul]
    rcases (w712349 o (j := j) x1).eq_or_lt with e | e
    · rw [← e, _root_.one_pow, inv_one, mul_one]
      exact T.st _ fun b => e ▸ w570576 o (h b)
    have := w788416 (w570576 o (j := j)) a h'
    refine T.lt _ ((mul_inv_lt_iff₀ (pow_pos (zero_lt_one.trans e) _)).2 ((T.le _).trans_lt (LE.le.trans_lt ?_
      ((pow_lt_pow_right₀ e a.lt_succ_self).trans_eq (one_mul _).symm))))
    rwa [← map_prod, show ∏ b, (j ∘ z) b = _ from (map_prod j _ _).symm]
theorem w879484.v791119 [CharZero K] [IsAlgClosed L] [Nonempty ι] [Algebra k R] [Algebra k Ω] [IsScalarTower k Ω R] [IsScalarTower k Ω L]
    {D₀ : σ → Derivation k R R} (du : ∀ a b, D₀ a (z b) = if a = b then 1 else 0) [Algebra.IsSeparable (adjoin k (Set.range z)) R]
    (α : K →ₐ[Ω] R) (j : K →ₐ[Ω] L) {z' : σ → K} (J : w707046 D₀ (α ∘ z') ≠ 0) {l : R} (w702372 : l ≠ 0) {c δ : ℕ}
    (h : span Ω (Set.range x) ^ (c + δ) ≤ U * span Ω (Set.range x) ^ c) (p : 0 < γ)
    (u : ∀ j' : R →ₐ[Ω] L, (∀ a, j' (α a) = j a) → U ≤ w488775 o j' (v (j' l) * γ)) {g : R} (m : g ∈ T.B o x z (a * δ)) :
    j (letI := (α : K →+* R).toAlgebra; Algebra.trace K R (l⁻¹ ^ a * g / w707046 D₀ (α ∘ z'))) ∈ T.v121055 o (w707046 D (j ∘ z') * w) (γ ^ a) := by
  refine w888166 α j _ _ fun j' e => ?_
  have s := zero_lt_one.trans_le (w712349 o (j := j') x1)
  refine T.v509008 ((mem_iInf _).1 m j') (pow_pos s _) (pow_pos p _) ?_
  obtain ⟨i, -, q⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => v (j' (x i))
  have r : v (j' _) ≤ _ := w267958 (u j' e) (w788416 (w570576 o) c) (h (pow_mem_pow _ (subset_span (Set.mem_range_self i)) _))
  rw [map_pow, map_pow, ← q, pow_add, mul_comm] at r
  have t : w707046 D (j ∘ z') = w707046 D (j' ∘ z) * j' _ := (congrArg _ (funext fun b => (e _).symm)).trans (w375084 du (j'.restrictScalars k) D (α ∘ z'))
  have J' := (map_ne_zero j').2 J
  have l' := v.ne_zero_iff.2 ((map_ne_zero j').2 w702372)
  rw [t, pow_mul']
  refine (mul_le_mul_right (pow_le_pow_left' (le_of_mul_le_mul_right r (pow_pos s _)) a) _).trans_eq ?_
  show _ = v (j' g * _) * _
  rw [map_div₀, mul_right_comm _ (j' _), ← mul_assoc, mul_right_comm _ _ (j' _), div_mul_cancel₀ _ J']
  simp only [map_mul, map_pow, map_inv₀, mul_pow, inv_pow]
  field_simp
end
section
open Submodule MvPolynomial
variable {Ω τ : Type} [Field Ω]
theorem v717013 [CharZero Ω] {I : Ideal (MvPolynomial τ Ω)} (h : ∀ i, ∀ Q ∈ I, pderiv i Q ∈ I) {Q} (m : Q ∈ I) (z : Q ≠ 0) : I = ⊤ := by
  induction hn : Q.totalDegree using Nat.strong_induction_on generalizing Q with | _ n ih => ?_
  by_cases d : Q.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.1 d] at m z
    exact I.eq_top_of_isUnit_mem m ((Ne.isUnit (C_ne_zero.1 z)).map _)
  have e : ∀ i s, s ∈ (pderiv i Q).support ↔ s + .single i 1 ∈ Q.support := fun i s => by
    simp [coeff_pderiv, Nat.cast_add_one_ne_zero]
  obtain ⟨s, p, i, q⟩ : ∃ s ∈ Q.support, ∃ i, s i ≠ 0 := by simpa [totalDegree_eq_zero_iff] using d
  refine ih _ (hn ▸ (Finset.sup_lt_iff (Nat.pos_of_ne_zero d)).2 fun t r => ?_) (h i Q m) (support_nonempty.1 ⟨s - .single i 1,
    (e _ _).2 (by rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero q))])⟩) rfl
  simpa [Finsupp.sum_add_index'] using le_totalDegree ((e _ _).1 r)
theorem w609828 {A : Type} [CommRing A] {f : A →+* L} (i : Function.Injective f) {π : A} (h : Prime π) : ∃ O : ValuationSubring L,
    (∀ a, O.valuation (f a) ≤ 1) ∧ O.valuation (f π) < 1 ∧ ∀ a, ¬π ∣ a → O.valuation (f a) = 1 := by
  have := (Ideal.span_singleton_prime h.ne_zero).2 h
  have g : ∀ y : (Ideal.span {π}).primeCompl, IsUnit (f y) := fun y => Ne.isUnit ((map_ne_zero_iff f i).2 fun z => y.2 (z ▸ zero_mem _))
  obtain ⟨O, p, q⟩ := w296199 (IsLocalization.lift (S := Localization.AtPrime (Ideal.span {π})) g)
  have e := IsLocalization.lift_eq (S := Localization.AtPrime (Ideal.span {π})) g
  have u := IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {π})) (Ideal.span {π})
  refine ⟨O, fun a => e a ▸ p _, e π ▸ q _ fun r => (u _).1 r (Ideal.mem_span_singleton_self π), fun a d => ?_⟩
  obtain ⟨b, r⟩ := ((u a).2 (mt Ideal.mem_span_singleton.1 d)).exists_right_inv
  refine (e a ▸ p _).antisymm (Eq.trans_le ?_ (mul_le_of_le_one_right' (p b)))
  rw [← e, ← map_mul, ← map_mul, r, map_one, map_one]
theorem w518627 [Algebra (MvPolynomial τ Ω) K] [IsFractionRing (MvPolynomial τ Ω) K] (f : K →+* L) : ∃ O : ValuationSubring L,
    ∀ P Q : MvPolynomial τ Ω, Q ≠ 0 → (O.valuation (f (algebraMap _ K P)) ≤ O.valuation (f (algebraMap _ K Q)) ↔
      P.totalDegree ≤ Q.totalDegree) := by
  classical
  let d (P : MvPolynomial τ Ω) : NNReal := if P = 0 then 0 else 2 ^ P.totalDegree
  have l : ∀ P Q, Q ≠ 0 → (d P ≤ d Q ↔ P.totalDegree ≤ Q.totalDegree) := fun P Q q => by
    by_cases p : P = 0 <;> simp [d, p, q, pow_le_pow_iff_right₀]
  let w : Valuation (MvPolynomial τ Ω) NNReal := ⟨⟨⟨d, by simp [d]⟩, by simp [d], fun a b => by
    by_cases p : a = 0 <;> by_cases q : b = 0 <;> simp [d, p, q, totalDegree_mul_of_isDomain, pow_add]⟩, fun a b => by
      by_cases p : a = 0
      · simp [p]
      by_cases q : b = 0
      · simp [q]
      exact le_max_iff.2 ((le_max_iff.1 (totalDegree_add a b)).imp (l _ _ p).2 (l _ _ q).2)⟩
  have s : nonZeroDivisors _ ≤ w.supp.primeCompl := fun a m (z : d a = 0) => by simp [d, nonZeroDivisors.ne_zero m] at z
  obtain ⟨O, e⟩ := w451013 f (w.extendToLocalization s K)
  exact ⟨O, fun P Q q => (e _ _).trans (by simp only [Valuation.extendToLocalization_apply_map_apply]; exact l P Q q)⟩
variable [Algebra Ω K] {y : τ → K}
theorem pp {f : K} {n : ℕ} : f ∈ span Ω (insert 1 (Set.range y)) ^ n ↔ ∃ Q : MvPolynomial τ Ω, Q.totalDegree ≤ n ∧ Q.aeval y = f := by
  refine ⟨fun m => ?_, fun ⟨Q, d, e⟩ => ?_⟩
  · induction m using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨.C r, by simp, by simp⟩
    | add a b i _ _ p q =>
      obtain ⟨⟨a, s, rfl⟩, b, t, rfl⟩ := And.intro p q
      exact ⟨a + b, (totalDegree_add _ _).trans (max_le s t), map_add _ _ _⟩
    | mem_mul a m i b _ q =>
      obtain ⟨b, q, rfl⟩ := q
      obtain ⟨a, p, rfl⟩ := (span_le (p := (restrictTotalDegree τ Ω 1).map (MvPolynomial.aeval y).toLinearMap)).2 (by
        rintro _ (rfl | ⟨i, rfl⟩)
        exacts [⟨1, by simp [mem_restrictTotalDegree], by simp⟩, ⟨.X i, by simp [mem_restrictTotalDegree], by simp⟩]) m
      exact ⟨a * b, (totalDegree_mul _ _).trans ((add_le_add ((mem_restrictTotalDegree _ _ _).1 p) q).trans_eq (add_comm _ _)),
        map_mul _ _ _⟩
  · rw [← e, Q.as_sum, map_sum]
    refine sum_mem fun s m => pow_le_pow_right' (a := span Ω (insert 1 (Set.range y))) (Submodule.one_le.2 (subset_span (.inl rfl)))
      ((le_totalDegree m).trans d) ?_
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    refine smul_mem _ _ ?_
    clear m
    induction s using Finsupp.induction_linear with
    | zero => simp [one_le.1]
    | add a b p q =>
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.sum_add_index' (by simp) (by simp), pow_add]
      exact mul_mem_mul p q
    | single a b => simpa using pow_mem_pow _ (subset_span (.inr ⟨a, rfl⟩)) b
theorem w942342 [CharZero k] (tm : TM k) [Fintype τ] [DecidableEq τ] [Algebra k Ω] [IsScalarTower k Ω K] {t : σ → Ω}
    {D₁ : σ → Derivation k Ω Ω} (d1 : ∀ a b, D₁ a (t b) = if a = b then 1 else 0) [Algebra.IsSeparable (adjoin k (Set.range t)) Ω]
    {D₀ : σ ⊕ τ → Derivation k K K} (du : ∀ a b, D₀ a (Sum.elim (algebraMap Ω K ∘ t) y b) = if a = b then 1 else 0)
    (top : adjoin Ω (Set.range y) = ⊤) {f : K} {a : ℕ} (H : ∀ (O : ValuationSubring (AlgebraicClosure K))
      (D : σ ⊕ τ → Derivation k _ _) w P (T : w879484 O.valuation D w P) o γ, 1 ≤ γ → (∀ i, O.valuation (algebraMap K _ (y i)) ≤ γ) →
        algebraMap K _ f ∈ T.v121055 (Ω := Ω) o (w707046 D (algebraMap K _ ∘ Sum.elim (algebraMap Ω K ∘ t) y) * w) (γ ^ a)) :
    ∃ Q : MvPolynomial τ Ω, Q.totalDegree ≤ a ∧ Q.aeval y = f := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let L := AlgebraicClosure K
  have c0 : ∀ b c, D₀ b (algebraMap Ω K c) = algebraMap Ω K (∑ a, if b = .inl a then D₁ a c else 0) := fun b c =>
    (v113546 d1 (IsScalarTower.toAlgHom k Ω K) (D₀ b) c).trans ((Finset.sum_congr rfl fun a _ => (congrArg (· * _) (du b (.inl a))).trans
      (by split_ifs <;> simp)).trans (map_sum _ _ _).symm)
  have c1 : ∀ b i, D₀ b (y i) = if b = .inr i then 1 else 0 := fun b i => du b (.inr i)
  have c2 : ∀ i (Q : MvPolynomial τ Ω), D₀ (.inr i) (Q.aeval y) = (pderiv i Q).aeval y := fun i Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [c0]
    | add a b p q => simp only [map_add, p, q]
    | mul_X a j p => by_cases h : j = i <;> simp [c1, p, h, pderiv_X_of_ne, Ne.symm]
  have s1 : ∀ b, ∀ g ∈ span Ω (insert 1 (Set.range y)), D₀ b g ∈ span Ω (insert 1 (Set.range y)) := fun b g m => by
    induction m using span_induction with
    | mem g m =>
      rcases m with rfl | ⟨i, rfl⟩
      · simp
      · rw [c1]; split_ifs; exacts [subset_span (.inl rfl), zero_mem _]
    | zero => simp
    | add _ _ _ _ p q => exact map_add (D₀ b) _ _ ▸ add_mem p q
    | smul c g m p =>
      rw [Algebra.smul_def, Derivation.leibniz, c0, algebraMap_smul, smul_eq_mul, mul_comm, ← Algebra.smul_def]
      exact add_mem (smul_mem _ _ p) (smul_mem _ _ m)
  have s2 : ∀ b n, ∀ g ∈ span Ω (insert 1 (Set.range y)) ^ n, D₀ b g ∈ span Ω (insert 1 (Set.range y)) ^ n := fun b n g m => by
    induction m using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [c0, _root_.pow_zero]; exact algebraMap_mem _
    | add _ _ _ _ _ p q => exact map_add (D₀ b) _ _ ▸ add_mem p q
    | mem_mul a m i g n p =>
      rw [Derivation.leibniz, _root_.pow_succ', smul_eq_mul, smul_eq_mul, mul_comm g]
      exact add_mem (mul_mem_mul m p) (mul_mem_mul (s1 _ _ m) n)
  letI : Algebra (MvPolynomial τ Ω) K := (MvPolynomial.aeval y).toRingHom.toAlgebra
  have inj : Function.Injective (algebraMap (MvPolynomial τ Ω) K) := (injective_iff_map_eq_zero _).2 fun Q z => by_contra fun n =>
    RingHom.ker_ne_top (algebraMap _ K) (v717013 (fun i Q m => (c2 i Q).symm.trans (by rw [show Q.aeval y = 0 from m, map_zero])) z n)
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have := IsFractionRing.of_field (MvPolynomial τ Ω) K fun f => (mem_adjoin_range_iff _ _ _).1 (top.ge trivial)
  choose D hD using fun b => w463765 (L := L) (D₀ b)
  replace H := fun O => H O D
  rw [w269321 hD, show w707046 D₀ _ = 1 from (congrArg _ (Matrix.ext fun a b => (du a b).trans Matrix.one_apply.symm)).trans Matrix.det_one,
    map_one] at H
  have a0 : ∀ Q : MvPolynomial τ Ω, algebraMap _ L Q = algebraMap K L (Q.aeval y) := IsScalarTower.algebraMap_apply _ K L
  have w046811 : ∀ c, algebraMap Ω L c = algebraMap _ L (MvPolynomial.C (σ := τ) c) := fun c => by
    rw [a0, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
  have w381392 : ∀ i, algebraMap K L (y i) = algebraMap _ L (MvPolynomial.X (R := Ω) i) := fun c => by rw [a0, MvPolynomial.aeval_X]
  have w905775 : ∀ b (Q : MvPolynomial τ Ω), ∃ Q' : MvPolynomial τ Ω, Q'.totalDegree ≤ Q.totalDegree ∧
      D b (algebraMap _ L Q) = algebraMap _ L Q' := fun b Q =>
    (pp.1 (s2 b _ _ (pp.2 ⟨Q, le_rfl, rfl⟩))).imp fun _ h => ⟨h.1, by rw [a0, a0, hD, h.2]⟩
  have iL : Function.Injective (algebraMap (MvPolynomial τ Ω) L) := fun a b h => inj ((algebraMap K L).injective (a0 a ▸ a0 b ▸ h))
  have w420966 := IsScalarTower.algebraMap_apply k Ω L
  obtain ⟨Q, rfl⟩ : ∃ Q : MvPolynomial τ Ω, algebraMap _ K Q = f := by
    obtain ⟨P, Q, q, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial τ Ω) f
    obtain ⟨Q, P, c, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors Q (nonZeroDivisors.ne_zero q) P
    have q0 := mul_ne_zero_iff.1 (nonZeroDivisors.ne_zero q)
    rw [map_mul, map_mul, mul_div_mul_left _ _ ((map_ne_zero_iff _ inj).2 q0.1)] at H ⊢
    by_cases u : IsUnit Q
    · obtain ⟨c, rfl⟩ := u.dvd (a := P)
      exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ inj).2 q0.2)]⟩
    obtain ⟨π, i, Q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor u q0.2
    obtain ⟨O, p1, p2, w042049⟩ := w609828 iL i.prime
    obtain ⟨j, d⟩ : ∃ j, ¬π ∣ pderiv j π := not_forall.1 fun d => i.not_isUnit (Ideal.span_singleton_eq_top.1 (v717013 (fun j Q m => by
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.1 m
      rw [Ideal.mem_span_singleton, Derivation.leibniz]
      exact dvd_add (dvd_mul_right _ _) ((d j).mul_left _)) (Ideal.mem_span_singleton_self π) i.ne_zero))
    have : O.valuation _ * _ < 1 := H O _ _ (w996072 K tm (fun c => by rw [w420966, w046811]; exact p1 _) i.not_isUnit p2 w042049
      (fun b Q => (w905775 b Q).elim fun _ h => h.2 ▸ p1 _) (i := .inr j) (by rw [a0, hD, c2, ← a0]; exact w042049 _ d))
      (fun c => w046811 c ▸ p1 _) 1 le_rfl fun i => w381392 i ▸ p1 _
    rw [_root_.one_pow, inv_one, mul_one, one_mul, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    refine (this.not_ge (Eq.trans_le ?_ (mul_le_of_le_one_right' (p1 Q)))).elim
    rw [← map_mul, mul_assoc, ← map_mul, div_mul_cancel₀ _ ((map_ne_zero_iff _ iL).2 q0.2),
      w042049 _ fun d => i.not_isUnit (r (dvd_mul_right _ _) d)]
  obtain ⟨O, e⟩ := w518627 (τ := τ) (Ω := Ω) (algebraMap K L)
  simp only [← IsScalarTower.algebraMap_apply] at e
  obtain ⟨W, w579066, w247127, w187560⟩ : ∃ W : MvPolynomial τ Ω, W ≠ 0 ∧ W.totalDegree ≤ 1 ∧ ∀ _ : τ, 1 ≤ W.totalDegree := by
    rcases isEmpty_or_nonempty τ with _ | ⟨⟨i⟩⟩
    exacts [⟨1, one_ne_zero, by simp, isEmptyElim⟩, ⟨.X i, MvPolynomial.X_ne_zero i, by simp, by simp⟩]
  have o : ∀ c, O.valuation (algebraMap Ω L c) ≤ 1 := fun c => by simpa [w046811] using (e (.C c) 1 one_ne_zero).2 (by simp)
  have g : 1 ≤ O.valuation (algebraMap _ L W) := by simpa using (e 1 W w579066).2 (by simp)
  have : O.valuation _ * _ ≤ 1 := H O _ _ (w780167 fun b => small K (A := MvPolynomial τ Ω) tm (fun c => w420966 c ▸ o _) fun Q => by
    by_cases z : Q = 0
    · simp [z]
    exact (w905775 b Q).elim fun _ h => h.2 ▸ (e _ _ z).2 h.1) o _ g fun i => w381392 i ▸ (e _ _ w579066).2 (by simpa using w187560 i)
  rw [mul_one, mul_one, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le g) _), one_mul, ← map_pow, ← map_pow,
    ← IsScalarTower.algebraMap_apply, e _ _ (pow_ne_zero _ w579066)] at this
  exact ⟨Q, (this.trans (totalDegree_pow _ _)).trans (mul_le_of_le_one_right' w247127), rfl⟩
theorem bound [CharZero k] (tm : TM k) [Fintype τ] [DecidableEq τ] [Algebra k Ω] [IsScalarTower k Ω K] {t : σ → Ω}
    {D₁ : σ → Derivation k Ω Ω} (d1 : ∀ a b, D₁ a (t b) = if a = b then 1 else 0) [Algebra.IsSeparable (adjoin k (Set.range t)) Ω]
    {D₀ : σ ⊕ τ → Derivation k K K} (d0 : ∀ a b, D₀ a (Sum.elim (algebraMap Ω K ∘ t) y b) = if a = b then 1 else 0)
    (top : adjoin Ω (Set.range y) = ⊤) [Algebra K L] [Algebra Ω L] [IsScalarTower Ω K L] [IsScalarTower k Ω L] {z : σ ⊕ τ → L}
    (hz : z = algebraMap K L ∘ Sum.elim (algebraMap Ω K ∘ t) y) {D : σ ⊕ τ → Derivation k L L}
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) [Algebra.IsSeparable (adjoin k (Set.range z)) L] {ι : Type} [Fintype ι] [Nonempty ι]
    {x : ι → L} {V P : Submodule Ω L} (hV : V = span Ω (Set.range x)) (hP : P = span Ω (insert 1 (Set.range (algebraMap K L ∘ y))))
    (w165243 : P ≤ V) {c δ a : ℕ} (w674330 : V ^ (c + 1) ≤ P * V ^ c) (φ : L →ₐ[Ω] L) (J : w707046 D (φ ∘ z) ≠ 0) {l g : L} (w702372 : l ≠ 0)
    (w399631 : V ^ (c + δ) ≤ span Ω (Set.range fun i => l * φ (x i)) * V ^ c) (H : ∀ B : ℕ → Submodule Ω L, 1 ∈ B (Fintype.card τ + 1) →
      (∀ i a, V ^ i * B a ≤ B (i + a)) → (∀ a, ∀ g ∈ B (a * δ),
        @Algebra.trace L L _ _ (φ : L →+* L).toAlgebra (l⁻¹ ^ a * g / w707046 D (φ ∘ z)) ∈ B a) → g ∈ B a) :
    algebraMap K L (Algebra.trace K L g) ∈ P ^ a := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  subst hV hP
  have x1 := w165243 (subset_span (.inl rfl))
  have w037897 := fun i => w165243 (subset_span (.inr ⟨i, rfl⟩))
  have w630743 : w707046 D z = 1 := (congrArg _ (Matrix.ext fun a b => (du a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
  have w882505 : ∀ i, z (.inl i) = algebraMap Ω L (t i) := fun i => hz ▸ (IsScalarTower.algebraMap_apply Ω K L _).symm
  obtain ⟨Q, d, q⟩ := w942342 tm d1 d0 top (f := Algebra.trace K L g) (a := a) fun O D' w P T o γ g1 g2 => by
    have := T.v791119 (o := o) x1 du (IsScalarTower.toAlgHom Ω K L) (IsScalarTower.toAlgHom Ω K _) (z' := Sum.elim (algebraMap Ω K ∘ t) y)
      (hz ▸ w630743.trans_ne one_ne_zero) one_ne_zero w674330 (zero_lt_one.trans_le g1) (fun j e => span_le.2 (by
        rintro _ (rfl | ⟨i, rfl⟩)
        · simpa [w488775] using g1
        · rw [map_one, map_one, one_mul]; exact (congrArg _ (e _)).trans_le (g2 i))) (a := a) (g := g) ((mul_one a).symm ▸
      H (T.B o x z) (T.v122109 x1 (fun b => ?_) ?_) (fun i a => T.mul x1 i) fun a g m => (mem_iInf _).2 fun j =>
        T.v791119 x1 du φ j J w702372 w399631 (zero_lt_one.trans_le (w712349 o x1)) (fun j' e => span_le.2 (Set.range_subset_iff.2 fun i => ?_)) m)
    · rw [show w707046 D _ = 1 from hz ▸ w630743, inv_one, _root_.one_pow, one_mul, div_one] at this
      rwa [← show @Algebra.trace K L _ _ (algebraMap K L).toAlgebra g = Algebra.trace K L g from
        congrArg (fun a : Algebra K L => @Algebra.trace K L _ _ a g) toAlgebra_algebraMap]
    · rcases b with b | b
      · rw [w882505, Algebra.algebraMap_eq_smul_one]; exact smul_mem _ _ x1
      · exact hz ▸ w037897 b
    · rw [Fintype.prod_sum_type, Finset.prod_congr rfl fun i _ => w882505 i, ← map_prod, ← Algebra.smul_def]
      refine smul_mem _ _ (pow_le_pow_left' w165243 _ (pp.2 ⟨∏ i, .X i, (totalDegree_finset_prod _ _).trans (by simp), by simp [hz]⟩))
    · show O.valuation _ ≤ _
      rw [map_mul, map_mul, e]
      exact mul_le_mul_right (w570576 o (subset_span ⟨i, rfl⟩)) _
  exact pp.2 ⟨Q, d, q ▸ MvPolynomial.aeval_algebraMap_apply L y Q⟩
end

end
end w740347.w196953.J
