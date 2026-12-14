import P.M25323
set_option autoImplicit false

namespace w740347.w821864
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace w961996
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def w156232 (W : ValuationSubring K) : W →+* w452652 W := residue W
theorem w579117 (h : a ∈ W) : w398963 W a = w156232 W ⟨a, h⟩ := dif_pos h
theorem w155066 (a : W) : w398963 W a = w156232 W a := dif_pos a.2
theorem w942665 (h : a ∉ W) : w398963 W a = 0 := dif_neg h
theorem w360410 : w398963 W 0 = 0 := (w155066 0).trans (map_zero _)
theorem w499298 : w398963 W 1 = 1 := (w155066 1).trans (map_one _)
theorem w571952 (h : a ∈ W) (k : b ∈ W) : w398963 W (a + b) = w398963 W a + w398963 W b :=
  (w155066 ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, w579117 h, w579117 k])
theorem w332196 (h : a ∈ W) (k : b ∈ W) : w398963 W (a - b) = w398963 W a - w398963 W b :=
  (w155066 ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, w579117 h, w579117 k])
theorem w485818 (h : a ∈ W) (k : b ∈ W) : w398963 W (a * b) = w398963 W a * w398963 W b :=
  (w155066 ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, w579117 h, w579117 k])
theorem w606341 (h : a ∈ W) (n : ℕ) : w398963 W (a ^ n) = w398963 W a ^ n := (w155066 ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, w579117 h])
theorem w463196 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : w398963 W (∑ i ∈ s, f i) = ∑ i ∈ s, w398963 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w360410
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, w571952 (h a) (sum_mem fun i _ => h i), ih]
theorem w364730 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : w398963 W (∏ i ∈ s, f i) = ∏ i ∈ s, w398963 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w499298
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, w485818 (h a) (prod_mem fun i _ => h i), ih]
theorem w806458 (x : w452652 W) : ∃ a ∈ W, w398963 W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (w155066 a).trans e⟩
theorem w397593 (h : a ∈ W) : w398963 W a = 0 ↔ W.valuation a < 1 := by
  rw [w579117 h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem w625997 (h : a ∈ W) : w398963 W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (w397593 h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem w772333 (a : K) : w398963 W a⁻¹ = (w398963 W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, w360410]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← w485818 k h, inv_mul_cancel₀ z, w499298])
  · rw [w942665 k, (w625997 h).2 (.inr k), inv_zero]
  · rw [w942665 h, (w625997 k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem w323419 {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (w452652 W) p] : PerfectField (w452652 W) := by
  let := ZMod.algebra (w452652 W) p
  have : Algebra.IsAlgebraic (ZMod p) (w452652 W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := w806458 x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, w579117 h, RingHom.ext_int (RingHom.comp _ _) ((w156232 W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem w404072 {α : K →+* K'} (e : W'.comap α = W) : ∃ β, w139207 W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((w156232 W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (w579117 (W := W') (a := α a) a.2).symm.trans ((w625997 (W := W') (a := α a) a.2).2 (((w625997 a.2).1 ((w155066 a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [w579117 h, w579117 (show α a ∈ W' from h)]; rfl
  · rw [w942665 h, w942665 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : w878349 W W'] {g : K'} {U : Submodule K K'}
theorem w523550 : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.w221899.1]; rfl
theorem w285060 (a : K) : w398963 W' (algebraMap K K' a) = algebraMap (w452652 W) (w452652 W') (w398963 W a) := (o.w221899.2 a).symm
theorem w237795 (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (w523550.2 h) k
theorem w894245 (h : a ∈ W) (k : g ∈ W') : w398963 W' (a • g) = w398963 W a • w398963 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, w485818 (w523550.2 h) k, w285060 (W := W)]
theorem w538126 {x : w452652 W'} : x ∈ w199037 W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ w398963 W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, w360410.trans (w942665 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, w360410⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, w571952 c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := w806458 c
    exact ⟨_, U.smul_mem t a, w237795 d b, w894245 d b⟩
variable {ι : Type} {f : ι → K'}
theorem w427647 (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ w398963 W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, w398963 W (c i) • w398963 W' (f i) :=
  ⟨sum_mem fun i _ => w237795 (k i) (h i), (w463196 s fun i => w237795 (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => w894245 (k i) (h i))⟩
theorem w086941 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (w452652 W) (w398963 W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ w398963 W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have w271445 : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, w271445, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((w427647 _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ w271445, w499298] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (w452652 W) (w398963 W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (w398963 W' (∑ i, c i • f i) = 0 → ∀ i, w398963 W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((w427647 _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, w271445, a, b⟩ := w086941 h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [w894245 ((W.mem_or_inv_mem _).resolve_left n) k, w772333, w942665 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ w271445 (c i) ▸ mul_mem this (a i)
theorem w950068 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (w452652 W) (w398963 W' ∘ f)) :
    w199037 W W' (span K (Set.range f)) ≤ span _ (Set.range (w398963 W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := w538126.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(w427647 _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem w500014 (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (w452652 W) (w398963 W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    w398963 W' g ∈ adjoin (w452652 W) (Set.range (w398963 W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ w398963 W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => w398963 W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (w364730 _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => w606341 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', w398963 W' u ≠ 0 ∧ w398963 W' u ∈ adjoin (w452652 W) (Set.range (w398963 W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, w499298 (W := W') ▸ one_ne_zero, w499298 (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, w271445, a, b⟩ := w086941 (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (w452652 W)).linearIndependent.map' (MvPolynomial.aeval (w398963 W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := w427647 Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ w271445, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, w780697, w991243, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : w398963 W' u ≠ 0) => not_or.1 (mt (w625997 a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [w485818 n (mul_mem u1 (not_not.1 (i v1 v2).2)), w485818 u1 (not_not.1 (i v1 v2).2), w772333, w285060 (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem w991243 (inv_mem v3))
  · rw [w942665 fun z => n (by
      have := (i u1 w780697).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 w780697).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem w002935 (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance w506339 : w682062 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem w120210 {K : Type} [Field K] [Algebra 𝕜 K] [w682062 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : w682062 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (w682062.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem v469795 (K : Type) [Field K] [Algebra 𝕜 K] [w682062 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := w682062.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 w682062.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem v113605 : ∀ᶠ p in w727035, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : w696482 𝕜} (r : v035323 W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [w682062 𝕜 K] [Algebra 𝕜 K'] [w682062 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem w628036 : ∀ᶠ p in w727035, Nonempty (w878349 (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := w404072 e; ⟨β, h⟩
theorem w086263 {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in w727035, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem w532367 : ∀ᶠ p in w727035, CharP (w452652 (W K p)) p ∧ PerfectField (w452652 (W 𝕜 p)) := by
  filter_upwards [v113605, r.w532367, w628036 r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : w452652 (W 𝕜 p)) = 0 := (map_natCast (w156232 _) p).symm.trans ((w155066 _).symm.trans ((w397593 (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), w323419 (p := p)⟩
theorem w731340 {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (span K s) = span _ (w398963 _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [w086263 r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((w950068 m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem v179057 {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w398963 (W K' p) a ∈ adjoin (w452652 (W K p)) (w398963 (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (w285060 (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [w571952 c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [w772333]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [w485818 c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in w727035, ∀ F : Subfield (w452652 (W K' p)), (∀ i, w398963 _ (f i) ∈ F) →
    (∀ c, w398963 _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := v469795 (𝕜 := 𝕜) K'
  have := w120210 (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [w628036 r 𝕜 K', w628036 r (adjoin 𝕜 (Set.range z)) K', w086263 r z, w086263 r b, r.w500014 K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := w806458 x
  rw [← b.sum_repr x] at k ⊢
  rw [(w427647 _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← w285060]
  refine mul_mem ((adjoin_le_iff (S := Set.range (w398963 (W K' p) ∘ z)) (T := F.toIntermediateField fun c : w452652 (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (w500014 m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := w806458 c
  exact (o.w221899.2 c).symm ▸ h' c
theorem v957874 {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in w727035, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (w398963 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ w398963 (W K' p) g' = w398963 _ g)) ∧ (w398963 (W K' p) g = 0 → w398963 (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := w002935 (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := w002935 h
  filter_upwards [w628036 r K K', w086263 r a, w086263 r (T ∘ a), w086263 r b, w086263 r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 w066881 w894543 w258653 i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := w427647 Finset.univ w066881 t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co w894543 i' (q' ▸ t'.1)
  have s' := w427647 Finset.univ w258653 s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [w332196 v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem w818011 {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) U ≤ w199037 _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := w002935 h
  filter_upwards [w086263 r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (w950068 m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end w961996
open w961996

theorem w537204 : w705646 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(w628036 r K K').and (w532367 r), fun _ _ _ _ => w538126, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (v957874 r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [w731340 (K := K) r h, k, eventually_all.2 fun i => v179057 r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (w452652 (W K p)) (w398963 (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.w221899.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [w731340 (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := w818011 r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, w731340 (K := K) r a, w731340 (K := K) r b, w731340 (K := K) r (a.mul b), w731340 (K := K) r (a.union b),
    w086263 r ((↑) : s → K'), w086263 r ((↑) : t → K')] with p k e1 e2 w694113 w033666 m m' o
  refine ⟨?_, by rw [← span_union, w033666, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, w694113, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => w485818 (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem v036057 : w602770 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, v957874 r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), v957874 r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, w838305⟩ := a C k j n i v g h
  obtain ⟨y, w223984, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, w360410.trans z.symm⟩
  have w862646 : x ∈ W L p := by_contra fun w => z (w838305.symm.trans (w942665 w))
  have w501625 : y ∈ W L p := by_contra fun w => z (y2.symm.trans (w942665 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right w223984)) (sub_mem w862646 w501625)).2 (by rw [w332196 w862646 w501625, w838305, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 w223984)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, w247127, w187560, w850106⟩ := (d x x1 w862646).1.2 this
  exact ⟨w, ⟨w247127, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ w187560).trans (map_zero _)))⟩, w850106.trans w838305⟩

end
end w740347.w821864
