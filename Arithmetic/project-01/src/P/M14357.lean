import P.M25323
import P.M78117
import P.M33084
import P.M25861
import P.M32420
import P.M82773
set_option autoImplicit false

namespace w740347.w196953.N.K
open MvPolynomial IntermediateField Set Function Submodule w955610 Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem w456248 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem w198960 (i : σ) : O.valuation (x i) ≤ w874281 O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem w471735 {c} (h : ∀ i, O.valuation (x i) ≤ c) : w874281 O x ≤ c := Finset.sup_le fun i _ => h i
theorem v570682 (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ w874281 O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact w198960 i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.w740347.w196953.N.w417231.w770300 {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : w417231 I ℓ) (n : w396723 I ℓ x) (o : Over Ω O) :
    w874281 O x ≤ w874281 O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine w471735 fun j => le_trans ((w456248 O z).2 ?_) (w198960 (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (w456248 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.v957874]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem w237661 (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem w332052 {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class w682062 (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def w042696 : Prop := ∀ (E L σ : Type) [Field E] [w682062 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), w196953 (k := ℚ) Z D₀ → w963519 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, w307492 ℚ O u → w527511 D u ≠ 0 ∧ ∃ u' i D', w196953 (k := ℚ) u' D' ∧ w196953.w385141 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (v511422 D' Z * u' i) * w527511 D u)
theorem w754151 : w042696 := by
  intro E L σ _ w510753 _ _ _ _ _ ψ Z D₀ n D y w512847 cr hy
  let _ := ψ.toAlgebra
  have := w512847.fin
  have w148793 : IsTranscendenceBasis ℚ Z := w512847.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, w271445, hj⟩ := w101421.w370779 w148793 w512847.dual cr.tb cr.dual hy
  refine ⟨j, w271445, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have w753228 := w101421.w126604 cr.tb u0 ht hw
  obtain ⟨u', w663818, h1, h2, pr⟩ := w101421.v918387 w148793 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (w474649 E σ u' w510753.fg w663818).1
  refine ⟨w101421.w431777 w753228 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (w101421.v761359 w753228 hk u0 ht hw (fun N K h c hc => ?_) e w663818 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.w050328 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem w510753 [w682062 Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : w682062 R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (w682062.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [w682062 Ω] (Φ : S.w889322 ℚ Ω)
structure w892023 (ℓ : Fin (Φ.κ + 1) → w387038 Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  w408590 : w417231 Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  w951349 : w396723 Φ.I ℓ x
  ind : AlgebraicIndependent Ω (w580876 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : w387038 Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem w358310 : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), w892023 Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.w281695 Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := v439092 Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := w265628 (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [v159054, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → w387038 Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : w417231 Φ.I ℓ := ⟨Φ.hom, Φ.w281695, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (w343748 (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := w735673 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : w396723 Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.v957874, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = w580876 ℓ ζ :=
    ⟨Fin.cons u (w580876 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := w735673 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (w237661 v 0).mul (h.w318804 (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := w333897 Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (w429067 E.val.injective).1 n, .of_comp E.val (by rwa [← w338570]), s,
    fun P d p q => (k P).1 (by rw [w387345 p, w468006, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → w387038 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem w228591 (z : w430761 Φ.I x) : w430761 Φ.I (v987712 Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem w234702 (x : Fin (Φ.M + 1) → R) (j) : v987712 Φ.F x j ∈ span Ω (range x) ^ Φ.δ := w675248.2 ⟨_, Φ.w169362 j, rfl⟩
variable (g : w892023 Φ ℓ x)
include g
theorem w892023.v122109 : 1 ≤ span Ω (range x) := one_le.2 (g.w951349.2 ▸ pow_one (span Ω (range x)) ▸ w675248.2 ⟨_, g.w408590.one 0, rfl⟩)
theorem w892023.v042171 : IsTranscendenceBasis Ω (w580876 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (w735673 _ g.top fun j =>
  (g.w408590.w318804 _ g.w951349 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem w892023.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : w396723 Φ.I ℓ w) (i : AlgebraicIndependent Ω (w580876 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (w468310 g.top fun _ => ⟨g.w408590.w658563 g.w951349 g.ind n, g.w408590.w658563 n i g.w951349⟩).imp fun _ => _root_.funext
theorem w892023.v675756 (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.w408590.v675756 (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.w951349, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [w332052, g.top])
theorem w892023.v054334 : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = v987712 Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ w874281 O (v987712 Φ.F x) := fun O o u m =>
    (v570682 o (le_self_pow g.v122109 (by have := Φ.two; omega) m)).trans_eq (Φ.w455305 R O x (fun _ => o _) (fun _ => o _) g.w951349.1).symm
  obtain ⟨j, z⟩ : ∃ j, v987712 Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.v122109)).trans (w471735 (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((v987712 Φ.F x j)⁻¹ • v987712 Φ.F x))) (u / v987712 Φ.F x j) := fun u m =>
    (w635405 (Ω := adjoin Ω (range ((v987712 Φ.F x j)⁻¹ • v987712 Φ.F x))) fun O o =>
      (w456248 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (w471735 fun i => (w456248 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := w735673 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.v122109)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((v987712 Φ.F x j)⁻¹ • v987712 Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.v042171.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.w408590.v777704 Φ.pos (x := fun _ : Fin 1 => (v987712 Φ.F x j)⁻¹ • v987712 Φ.F x)
    (fun _ => ⟨⟨g.w408590.smul (w228591 g.w951349.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [w332052, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.v122109 0)
  refine ⟨(IntermediateField.val _).comp ψ, v987712 Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem w892023.sd (fx : w935359) (nu : w435170) (w627172 : w618294) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [w682062 R] {Y : Type} [Field Y] [w682062 Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = w580876 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : w224615 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.v364617 ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.v054334
  obtain ⟨_, D, d, m, m1⟩ := v072991 Y g.top (g.w408590.w318804 Y g.w951349 fun k => ⟨y k, congrFun hy k⟩) g.v122109
  have w761905 : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have w747348 := N.v042171 ht (w761905.isTranscendenceBasis_iff_isAlgebraic.2 (w735673 _ ty (w237661 y)))
  have w583709 : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.v042171 ht g.v042171 using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at w583709
  have w462446 : IsTranscendenceBasis ℚ (φ ∘ z) := (w583709.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    w583709.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z w682062.fg w583709).1
  obtain ⟨⟨E', f'⟩, w271445⟩ := fx R _ _ w682062.fg w462446
  replace w271445 := w271445 z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.w951349.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.w408590.w770300 g.w951349 o))
    fun a => w675248.2 ⟨_, g.w408590.one a, rfl⟩).and (nu Ω R _ _ x (v987712 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.w455305 R O x (fun _ => o _) (fun _ => o _) g.w951349.1).ge) (w234702 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => w081230 (φ : R →+* R) (a / v511422 E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change w081230 _ (s • a / _) = s • w081230 _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← w914740]
    exact congrArg (fun w => w081230 (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t w682062.fg ht).1, (fx Y _ _ w682062.fg w747348).1, E, f, w271445, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ w234702 x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (w627172 Ω Y R _ y a j w761905 ty fun O o => (v570682 o s).trans
      (pow_le_pow_left' ((g.w408590.w770300 g.w951349 o).trans (w471735 (Fin.cases (by rw [g.w951349.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact w198960 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @w221738 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self w271445]
    exact LinearMap.congr_fun s _
end
end w740347.w196953.N.K
