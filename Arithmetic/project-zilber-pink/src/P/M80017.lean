import P.M09907
import P.M97553
import P.M85509
import P.M93422
import P.M70851
import P.M59057

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.Ab
open Matrix w581521.L w581521.w418758
open w810138 (v460876 toR v886128 w040329)
open E (w870640)
open w245920 (w509195)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g} {i : v460876 g ℚ}

lemma w321829 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : w295602 D.n K) : (w541791 ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [w541791, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma w842981 (h : Set.InjOn ρ U) : Set.InjOn (w541791 ρ ℂ) (v015092 U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (w101330.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← w321829, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma w976570 {W : w810138.Lie g} {Y : v460876 g ℝ} (h : Y ∈ w810138.w398963 W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma w454622 {Y : v460876 g ℝ} {w : v460876 g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma w229953 (a b : v460876 g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma w009774 {w : v460876 g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ w398963 U) : Commute (toR w) (w541791 ρ ℝ x) :=
  (w934931 (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ w541791 ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ w541791 ρ ℝ))).2 (fun u a => by
    change toR w * w541791 ρ ℝ _ = w541791 ρ ℝ _ * toR w
    rw [w691505, ← toR, ← w229953, ← w229953, h u a]) m
def v825352 (r : Real D U ρ y τ) : w810138.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma w889417 (r : Real D U ρ y τ) {x} (m : x ∈ w398963 U) : w541791 ρ ℝ x ∈ w810138.w398963 (v825352 r) :=
  (w934931 (W := (w810138.w398963 (v825352 r)).comap (w541791 ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (w691505 ρ u).symm⟩) m
lemma w708108 (r : Real D U ρ y τ) {x} (m : x ∈ w398963 U) : w040329 τ * w541791 ρ ℝ x - w541791 ρ ℝ x * w040329 τ = (2 : ℝ) • w541791 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = w541791 ρ ℝ := LinearMap.ext fun x => (w934931 (W := LinearMap.eqLocus s (w541791 ρ ℝ))).2
    (fun u _ => (s1 u).trans (w691505 ρ u).symm) w889875
  exact s2 x m
lemma w824467 (l1 : w810138.v804937) (r : Real D U ρ y τ) : w810138.v970510 (v825352 r) τ := by
  have w962180 := w922871 r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← w691505, w708108 r (w663332 p)]
    exact Submodule.smul_mem _ _ (w889417 r (w962180 _ (w663332 p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => w990276.2 fun φ => ⟨w990276.1 m.1 φ, show ρ _ ∈ W from
      w321829 φ x ▸ w976570 (h ⟨w889417 r m.1, ?_⟩) φ⟩) p).2
  have e1 := w708108 r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (w708108 r (w962180 _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (w040329 τ), ← e1, w769347 r.1.1.1 m.2, map_neg] at e2
  change w040329 τ * w541791 ρ ℝ x + w541791 ρ ℝ x * w040329 τ = 0
  generalize w040329 τ = J, w541791 ρ ℝ x = X at j e2
  have w694113 : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) w694113, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma w614586 (w924829 : F.w311857) (h : w265173 y U ρ τ i) (d : D.w107538 U = U) (m : U ≤ D.v804134 y) : v825352 h.re ≤ w810138.v804134 τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, w597550, -⟩ := w924829 D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (v460876 g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • w040329 τ - w541791 ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.w040329 a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [w009774 p a1, (w229953 _ _).symm.trans ((congrArg toR q.symm).trans (w229953 _ _))])).smul_right _).sub_right (w009774 p a1)
  have w059037 : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, w617143, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', w020316, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (w020316.2 z w617143.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (w020316.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (w617143.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ w398963 (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := w990276.2 fun φ => ⟨w990276.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← w321829, ← sub_sub_cancel ((2⁻¹ : ℝ) • w040329 τ) (w541791 ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (w976570 (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      w454622 (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact w454622 (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine w454622 (sub_eq_zero.1 ?_) φ
    have e1 := w708108 r (w663332 q)
    have e2 : w541791 ρ ℝ (ad D.L ℝ a *ᵥ w729349 u) = w541791 ρ ℝ a * toR (ρ u) - toR (ρ u) * w541791 ρ ℝ a :=
      (w934931 (W := LinearMap.eqLocus (w541791 ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (w729349 u) ∘ₗ w447472 D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ w541791 ρ ℝ))).2 (fun v p => by
          change w541791 ρ ℝ (ad D.L ℝ _ *ᵥ _) = w541791 ρ ℝ _ * _ - _ * w541791 ρ ℝ _
          rw [w412362, w691505, w691505, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← w229953, ← w229953]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, w512220, add_mulVec, w605519, w796401.1 a2 _ (w663332 q), neg_zero, zero_add, e2, w691505, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.w481399 U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, w860166.1 c2 u u1.1, w605519 c v, w860166.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (w059037 u u1 v v1)⟩ (w597550.2.1 c c1 c' c2), by
      rw [w384980, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, w860166.1 c2 x p, add_zero, ← e, w512220, add_mulVec, w605519 c v, w860166.1 c1 v v1.1, neg_zero, add_zero]
  exact w059037 u u1 v v1

lemma v609327 {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def w912599 (R : Type) [CommRing R] (a : w295602 n ℤ) : w295602 n R := Int.castRingHom R ∘ a
lemma w089529 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : w295602 n ℤ) : f ∘ w912599 R a = w912599 R' a :=
  funext fun _ => map_intCast f _
lemma w016148 (a : w295602 n ℤ) : v337716 (w729349 (w684624 a)) = w912599 ℂ a := funext fun i => by simp [v337716, w729349, w684624, w912599]
lemma w023700 {U : w508236 n} {W : Submodule ℂ (w295602 n ℂ)} : v015092 U ≤ W ↔ ∀ a, w684624 a ∈ U → w912599 ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, w016148 a⟩), fun h => w121806 fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := w234091.w404253 x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← w016148, e, show v337716 (w729349 ((d : ℚ) • x)) = (d : ℂ) • v337716 (w729349 x) from funext fun i => by simp [v337716, w729349],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def w239167 (k : w870640) : Subgroup w509195 := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def v468098 {k : w870640} (H : Subgroup (w239167 k)) (k' : w870640) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : w239167 k, σ.1 ∈ w239167 k' → σ ∈ H
open Polynomial in
lemma w989811 (f1 : w230523.w459039) {k k₁ : w870640} [FiniteDimensional ℚ k] {H : Subgroup (w239167 k)} (h0 : H.index ≠ 0) (c : v468098 H k₁) :
    ∃ k', k ≤ k' ∧ v468098 H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : w509195, σ a = a → σ ∈ w239167 k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : w239167 k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : w239167 k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open w810138 w810138.w645496
variable (l1 : v804937) (w079641 : v972529) {σ : w509195} {v w : ℕ → v460876 g ℤ}
include l1 w079641
lemma w731828 (m : w180751 σ τ τ v) (m' : w180751 σ τ τ w) (c : w217070 3 (v 3) 1) (c' : w217070 3 (w 3) 1) {N : ℕ} (w314287 : 0 < N) :
    w293067 N (w N) = w293067 N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := w994896.w559952 l1 w079641 g σ τ τ τ v w 1 (one_mem _) m (by rwa [((w079641 g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (w994896.w422453 l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := w994896.w423111 (by rw [hA, w994896.w475960, v886128, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → w293067 N (u N) * w293067 N (v N) = 1 := fun N p => by rw [← map_mul, w205267.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => w234091.w674209.v609327 (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => w205267.2 (by
    rw [map_mul, map_mul, w205267.1 (m'.w555095 N N' p q), w205267.1 (m₁.w555095 N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (w205267 (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, w205267.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have w694113 : ∀ N, 0 < N → w293067 N (w N) = w293067 N (of B') * w293067 N (v N) := fun N p => by
    rw [← (w205267 (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have w033666 := w694113 3 three_pos
  rw [w205267.1 c, w205267.1 c', ← map_mul, mul_one] at w033666
  choose T hT using w205267.2 w033666.symm
  obtain rfl : β = v886128 (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg v886128 (Matrix.ext e1)).trans (w994896.w475960 d (of B'))))
  have w574061 : toR (v886128 (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.v805736.w418758.w410811 ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (w994896.w982188 w079641 b m.src).2
    rw [w229953, w229953, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← w574061, w810138.w814766, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * w040329 τ)) k)
  rw [w694113 N w314287, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma w241230 (base : w810138.w006228) (a1 : w496287) (w271599 : w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) {k : E.w870640} (o : Over k τ) {N : ℕ} (w314287 : 0 < N) :
    ∃ k' : E.w870640, FiniteDimensional ℚ k' ∧ ∀ σ ∈ w239167 k', ∃ v, w180751 σ τ τ v ∧ w217070 3 (v 3) 1 ∧ w217070 N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := w258983 (base g 1 one_pos) (w909425 w079641 base a1 (w994896.w149037 l1 w079641) w271599 c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, w731638⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, w748634⟩ := w128042 w079641 w271599 f1 b hM
  have := adjoin.finiteDimensional (((w143326 hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(w079641 g).1]; exact (congrArg (w913766 · τ) (Matrix.map_one _ rfl rfl)).trans ((w079641 g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (w731638 τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => w205267.2 ((w205267.1 (x.1.w555095 N M hM d)).trans (w205267.1 (w628060 d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end w581521.w260135.Ab
