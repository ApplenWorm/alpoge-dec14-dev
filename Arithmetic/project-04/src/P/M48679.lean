import P.M33133
import P.M28560
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w575661.P
open IntermediateField Set w803620 w803620.w451569 w258468.P w740347.w196953.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem w180072 {g : K} : g ∈ w987681 K D m ↔ algebraMap K N g ∈ w392597 D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((w392597 D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem w726233 (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : w927134 k O) : w927134 k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (w676138 : w803620.w846000) (f : w387038 (k := k) (algebraMap K N ∘ z) D)
include w676138 f
theorem w067924 (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (w676138 k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem w187179 (s : N ≃ₐ[K] N) (u : σ → N) : w707046 D (s ∘ u) = s (w707046 D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => w067924 w676138 f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem v308409 (s : N ≃ₐ[K] N) {g : N} (h : g ∈ w392597 D m) : s g ∈ w392597 D m := w602523.2 fun O o => by
  obtain ⟨u, p, q⟩ := w602523.1 h _ (w726233 s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [w187179 w676138 f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem w333150 (f' : w387038 (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ w987681 K D m ↔ c ^ m * g ∈ w987681 K D' m := by
  obtain ⟨e⟩ := w580538 f.tb f'.tb
  obtain ⟨c0, hc⟩ := (w676138 k N f.fg σ _ f.tb).2 _ _ (w252179 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (w707046 (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (w187179 w676138 (z := z' ∘ e) (w252179 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [w180072, w180072, w602523, w602523]
  refine forall₂_congr fun O _ => ?_
  rw [← w400288 D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit w676138 f in
theorem w430843 {ι : Type} [Fintype ι] {x : ι → K} {g : K} : w161820 D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ w987681 K D m ∧ ∀ i, x i * g ∈ w987681 K D m := by
  simp only [w977549, w180072, map_mul, Function.comp_apply]
theorem w410130 : w915273 k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ w987681 K D m ∧ ∀ i, y i * g ∈ w987681 K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, w586492, h⟩
    obtain ⟨c, c0, hc⟩ := w333150 w676138 f' f
    obtain ⟨e⟩ := w580538 f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) w586492, (hc m g).1 (w430843.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((w430843.1 h).2 _)⟩
  · rintro ⟨y, tb, g, w586492, h⟩
    obtain ⟨D', f', -⟩ := (w676138 k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := w333150 w676138 f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) w586492, w430843.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit w676138 f

theorem w703119 (w676138 : w803620.w846000) (w761743 : w803620.w942037) (w641148 : w803620.w710439) : w258468.P.w220016 := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := v021549.fin (v021549.top K f.fg)
  refine ⟨fun m => ⟨fun g h => w180072.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((w761743 k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ w180072.1 h), fun j w271445 h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => v308409 w676138 f s h
  · obtain ⟨σ', _, _, z', D', f', g, w586492, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ w586492, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (w017923 _ _)) w271445.ne')
  · obtain ⟨y, tb, g, w586492, h1, h2⟩ := (w410130 w676138 f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, w586492⟩, w443746 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ w586492).symm⟩
  · obtain ⟨g, h1, w586492⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ w987681 K D m, a / g ∈ adjoin k {a | a * g ∈ w987681 K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ w987681 K D m by rwa [div_mul_cancel₀ _ w586492])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ w987681 K D m}) K := w443746 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ w586492]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ w987681 K D m}
    obtain ⟨e⟩ := w580538 f.tb.of_comp_algebraMap t2
    exact (w410130 w676138 f).2 ⟨_, t2.comp_equiv e, g, w586492, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, w586492, h⟩ := (w641148 k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 w586492, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (w611169 _ (γ := fun _ => 1) fun s _ => w602523.1 (v308409 w676138 f s (w977549.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end w258468.w575661.P
