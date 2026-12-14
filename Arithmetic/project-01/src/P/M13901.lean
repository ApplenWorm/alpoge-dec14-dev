import Mathlib
import P.M77948
import P.M31203
import P.M44476
import P.M62630

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w668414

open Polynomial IntermediateField

theorem w267590 {w927159 K : Type*} [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K]
    (w396367 : Derivation w927159 K K) {x : K} (hx : w396367 x ≠ 0) : Transcendental w927159 x := by
  intro halg
  have hint : IsIntegral w927159 x := halg.isIntegral
  have hsep : (minpoly w927159 x).Separable := (minpoly.irreducible hint).separable
  have h := w396367.map_aeval (minpoly w927159 x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval w927159 x)))

theorem w707183 {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K] {s x : K}
    (hs : Transcendental w927159 s) (hK : FiniteDimensional w927159⟮s⟯ K) (hx : Transcendental w927159 x) :
    FiniteDimensional w927159⟮x⟯ K := by
  have hbs : IsTranscendenceBasis w927159 (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin w927159 {s}) (S := w927159⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis w927159 (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have w939158 : IsIntegral w927159⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin w927159⟮x⟯ {s}
  have h1 : FiniteDimensional w927159⟮x⟯ E := IntermediateField.adjoin.finiteDimensional w939158
  have hle : w927159⟮s⟯ ≤ E.restrictScalars w927159 :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower w927159⟮s⟯ (E.restrictScalars w927159) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars w927159) K :=
    Module.Finite.of_restrictScalars_finite w927159⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem w200661 {w927159 K : Type*} [Field w927159] [Field K] [Algebra w927159 K] {l : K}
    (hl : Transcendental w927159 l) (w308160 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : w927159[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero w308160)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap w927159 K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap w927159 K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := w927159) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end w733392.M.w668414

namespace w733392.M.w668414

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def w925347 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem w527504 (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : w925347 w b ≤ w925347 w a := by
  unfold w925347
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def v624098 (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (w925347 w) (by simp [w925347]) (by simp [w925347])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (w527504 w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (w527504 w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold w925347
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem w904696 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : v624098 w z = w925347 w z := rfl

theorem w568328 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ v624098 w z ↔ w z ≤ 1 := by
  rw [w904696]; unfold w925347
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem w665960 {w927159 K : Type} [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K] {s : K}
    (hK : FiniteDimensional w927159⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w733392.G.w932045 (κ := w927159) s v π →
      0 ≤ v y) :
    ∃ p : w927159[X], ((Algebra.norm w927159⟮s⟯ y : w927159⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin w927159 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton w927159 s⟩ : A) : w927159[X] →ₐ[w927159] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin w927159 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have w891251 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap w927159 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A w927159⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension w927159⟮s⟯ K
  have w010422 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← w568328]
    refine hy (v624098 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := w010422 P (algebraMap w927159 A c)
      have h2 := w010422 P (algebraMap w927159 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap w927159 K c) * P.valuation K (algebraMap w927159 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap w927159 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [w904696, w925347, this]; simp
    · rw [w568328]
      exact w010422 P ⟨s, Algebra.self_mem_adjoin_singleton w927159 s⟩
    · rw [w904696, w925347, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm w927159⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have w645884 : (a : K) ∈ Algebra.adjoin w927159 {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at w645884
  obtain ⟨p, hp⟩ := w645884
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end w733392.M.w668414

namespace w733392.M.w668414

open Polynomial IntermediateField

theorem w181437 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem w947735 {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (w868153 v x 0) ≤ 0 := by
  unfold w868153; split_ifs with h
  · exact h.le
  · simp

theorem w404129 (hG : w733392.G.w462054) : w733392.M.v773960 := by
  intro w927159 K _ _ _ _ s w396367 l l' w181343 w341381 w727552 Ψ hΨ
  obtain ⟨hs, hfin, hdl, w308160, w239942⟩ := w181343
  have w539228 : FiniteDimensional w927159⟮s⟯ K := hfin
  have w326185 : Transcendental w927159 l := w267590 w396367 hdl
  have w080430 : w396367 l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero w308160))) hdl
  have w836445 := w267590 w396367 w080430
  have w948087 : FiniteDimensional w927159⟮l⟯ K := w707183 hs w539228 w326185
  have w169730 : FiniteDimensional w927159⟮l⁻¹⟯ K := w707183 hs w539228 w836445
  have loc : ∀ t : K, Transcendental w927159 t → FiniteDimensional w927159⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w733392.G.w932045 (κ := w927159) t v π →
        0 ≤ v (w868153 v l' 0 * Ψ 0 2 * (w868153 v l 2)⁻¹) := by
    intro t ht w858620 v π w573381
    obtain ⟨h1, h2⟩ := hG w927159 K t ht w858620 v π w573381 (w396367.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine w150060 ((π / w396367 π) • w396367) (v := v) (π := π) ?_ w573381.2.2 ?_ ?_ w308160 w239942 w341381 w727552
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := w573381.1 (n : w927159) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w733392.G.w932045 (κ := w927159) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π w573381
    have h := loc l w326185 w948087 v π w573381
    have hl : ¬ v l < 0 := not_lt.2 w573381.2.1
    have e : w868153 v l 2 = 1 := by simp [w868153, hl]
    rw [e, inv_one, mul_one] at h
    exact w181437 (w947735 v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w733392.G.w932045 (κ := w927159) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π w573381
    have h := loc l⁻¹ w836445 w169730 v π w573381
    by_cases hl : v l < 0
    · have e : w868153 v l 2 = l⁻¹ := by simp [w868153, hl]
      rw [e, inv_inv, show w868153 v l' 0 * Ψ 0 2 * l = w868153 v l' 0 * (l * Ψ 0 2) by ring] at h
      exact w181437 (w947735              v l') h
    · have e : w868153 v l 2 = 1 := by simp [w868153, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (w181437 (w947735 v l') h)
  obtain ⟨p, hp⟩ := w665960 w948087 hA
  obtain ⟨q, hq⟩ := w665960 w169730 hB
  have w810129 : w927159⟮l⁻¹⟯ = w927159⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self w927159 l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self w927159 l⁻¹)))
  have w480127 : ∀ (w459039 w367924 : IntermediateField w927159 K), w459039 = w367924 → ∀ z : K,
      ((Algebra.norm w459039 z : w459039) : K) = ((Algebra.norm w367924 z : w367924) : K) := by
    rintro w459039 w367924 rfl z; rfl
  rw [w480127 _ _ w810129] at hq
  have hmul : ((Algebra.norm w927159⟮l⟯ (l * Ψ 0 2) : w927159⟮l⟯) : K) =
      l ^ Module.finrank w927159⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap w927159⟮l⟯ K (AdjoinSimple.gen w927159 l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := w200661 w326185 w308160 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have w143865 : Algebra.norm w927159⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 w143865

end w733392.M.w668414

namespace w733392.M

theorem w917723 : w733392.M.v773960 := w668414.w404129 w733392.G.w297170

end w733392.M
