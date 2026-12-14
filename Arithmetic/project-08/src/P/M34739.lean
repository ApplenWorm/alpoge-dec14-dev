module
public import P.M26827
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField

namespace w740362

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w088969 (k : Type) [Field k] : Subring (RatFunc k) where
  carrier := {r | r.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [RatFunc.intDegree_mul hx0 hy0]
    omega
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    simpa using hx

def w188203 (k : Type) [Field k] : Subring (RatFunc k) := (algebraMap k[X] (RatFunc k)).range

theorem w293835 {r : RatFunc k} : r ∈ w188203 k ↔ ∃ p : k[X], algebraMap k[X] (RatFunc k) p = r :=
  RingHom.mem_range

theorem w972506 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (r : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j) :
    ∑ l, φ (r l) * u l = ∑ j, φ (Matrix.vecMul r M j) * v j := by
  simp only [hu, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem w314262 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (M N : Matrix ι ι (RatFunc k))
    (v w : ι → K) (w573381 : ∀ j, v j = ∑ l, φ (N j l) * w l) (i : ι) :
    ∑ j, φ (M i j) * v j = ∑ l, φ ((M * N) i l) * w l := by
  rw [w972506 φ (M i) N v w w573381]
  rfl

theorem w177140 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) :
    ∑ l, φ ((1 : Matrix ι ι (RatFunc k)) i l) * w l = w i := by
  simp [Matrix.one_apply]

theorem w169929 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (S : Subring (RatFunc k))
    (M : Matrix ι ι (RatFunc k)) (hM : ∀ i j, M i j ∈ S) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j)
    (x : K) (hx : ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * u l) :
    ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * v l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨Matrix.vecMul r M, fun j => ?_, w972506 φ r M u v hu⟩
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hr l) (hM l j)


theorem w872270 {r : RatFunc k} : r ∈ w088969 k ↔ r.intDegree ≤ 0 := Iff.rfl

theorem w809287 {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι (RatFunc k))
    (hQ : ∀ i j, Q i j ∈ w088969 k) (w795580 : Q.det.intDegree = 0) (i j : ι) :
    Q⁻¹ i j ∈ w088969 k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ?_ ?_
  · rw [w872270, RatFunc.intDegree_inv, w795580, neg_zero]
  · let Q' : Matrix ι ι (w088969 k) := fun a b => ⟨Q a b, hQ a b⟩
    have hQ' : (w088969 k).subtype.mapMatrix Q' = Q := by
      ext a b
      rfl
    rw [← hQ', ← RingHom.map_adjugate]
    exact (Q'.adjugate i j).2

def v710062 (t : K) (ht : Transcendental k t) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))

theorem w733458 {t : K} (ht : Transcendental k t) (p : k[X]) :
    v710062 t ht (algebraMap k[X] (RatFunc k) p) = aeval t p := by
  rw [v710062, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem w771292 {t : K} (ht : Transcendental k t) (a b : k[X]) :
    v710062 t ht (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) = aeval t a / aeval t b :=
  RatFunc.liftAlgHom_apply_div _ _ a b

theorem w586608 {t : K} (ht : Transcendental k t) (r : RatFunc k) :
    v710062 t ht r = aeval t r.num / aeval t r.denom :=
  RatFunc.liftAlgHom_apply _ _ r

theorem w225617 {t : K} (ht : Transcendental k t) : v710062 t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, w733458, aeval_X]

theorem w196722 {t : K} (ht : Transcendental k t) (r : RatFunc k) : v710062 t ht r ∈ k⟮t⟯ := by
  have h : ∀ p : k[X], aeval t p ∈ k⟮t⟯ := fun p => by
    rw [← AdjoinSimple.algebraMap_gen k t, aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (AdjoinSimple.gen k t) p).2
  rw [w586608]
  exact div_mem (h _) (h _)

theorem w246589 {t : K} (ht : Transcendental k t) (c : k⟮t⟯) : ∃ r, v710062 t ht r = c := by
  have h : k⟮t⟯ ≤ (v710062 t ht).fieldRange := adjoin_simple_le_iff.mpr ⟨RatFunc.X, w225617 ht⟩
  exact AlgHom.mem_fieldRange.mp (h c.2)

theorem w598653 {t : K} (c : k⟮t⟯) (x : K) : c • x = (c : K) * x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

theorem w511356 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range v) = ⊤) (x : K) : ∃ r : ι → RatFunc k, x = ∑ l, v710062 t ht (r l) * v l := by
  have hx : x ∈ Submodule.span k⟮t⟯ (Set.range v) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mp hx
  choose r hr using fun l => w246589 ht (c l)
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w598653, hr]

theorem w238123 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hi : LinearIndependent k⟮t⟯ v) (r : ι → RatFunc k) (h : ∑ l, v710062 t ht (r l) * v l = 0) : r = 0 := by
  have h0 := Fintype.linearIndependent_iff.mp hi (fun l => ⟨v710062 t ht (r l), w196722 ht _⟩) (by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w598653])
  funext l
  have h1 := congrArg Subtype.val (h0 l)
  simpa using h1

theorem w971913 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {u v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range u) = ⊤) (M : Matrix ι ι (RatFunc k))
    (hu : ∀ l, u l = ∑ j, v710062 t ht (M l j) * v j) : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨r, hr⟩ := w511356 ht hs x
  obtain ⟨r', -, hr'⟩ := w169929 (v710062 t ht) ⊤ M (fun _ _ => Subring.mem_top _) u v hu x
    ⟨r, fun _ => Subring.mem_top _, hr⟩
  refine (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mpr ⟨fun l => ⟨v710062 t ht (r' l), w196722 ht _⟩, ?_⟩
  rw [hr']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w598653]

theorem w446108 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ w188203 k) ∧ x = ∑ l, v710062 t ht (r l) * v l := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => algebraMap _ _ (p l), fun l => w293835.mpr ⟨p l, rfl⟩, by simp only [w733458]⟩
  · rintro ⟨r, hr, rfl⟩
    simp only [w293835] at hr
    choose p hp using hr
    exact ⟨p, by simp only [← hp, w733458]⟩

theorem w920920 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ w088969 k) ∧ x = ∑ l, v710062 t ht (r l) * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    refine ⟨fun l => algebraMap _ _ (a l) / algebraMap _ _ (b l), fun l => ?_, by simp only [w771292]⟩
    rw [w872270]
    by_cases ha : a l = 0
    · simp [ha]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero (hb l)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := hab l
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun l => (r l).num, fun l => (r l).denom, fun l => (r l).denom_ne_zero, fun l => ?_,
      by simp only [w586608]⟩
    have := w872270.mp (hr l)
    unfold RatFunc.intDegree at this
    show (r l).num.natDegree ≤ (r l).denom.natDegree
    omega

end w740362

open w740362 in
theorem w310928 : w740362 := by
  intro hB k K _ _ _ _ _ t ht m e f he w162504 w664095 hf w596599 w945661
  classical
  choose A hA using fun i => w511356 ht w596599 (e i)
  have w557112 : (Matrix.of A).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw0
    apply w238123 ht he
    rw [w972506 (v710062 t ht) w (Matrix.of A) e f hA, hw]
    simp
  obtain ⟨P, Q, d, hP, hQ, w307765, w382668, hPQ⟩ := hB k m (Matrix.of A) w557112
  set φ := v710062 t ht with hφ
  set w682678 := P.map (algebraMap k[X] (RatFunc k)) with w895930
  set w391023 := P⁻¹.map (algebraMap k[X] (RatFunc k)) with w439222
  have w402315 : w682678 * w391023 = 1 := by
    rw [w895930, w439222, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have w595306 : w391023 * w682678 = 1 := by
    rw [w895930, w439222, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ω : Fin m → K := fun i => ∑ j, φ (w391023 i j) * e j
  have w963597 : ∀ i, e i = ∑ j, φ (w682678 i j) * ω j := fun i => by
    rw [w314262 φ w682678 w391023 ω e (fun j => rfl) i, w402315, w177140]
  have w906309 : ∀ i, ω i = ∑ j, φ ((Matrix.diagonal (fun l => RatFunc.X ^ d l) * Q : Matrix (Fin m) (Fin m) (RatFunc k)) i j) * f j := by
    intro i
    show ∑ j, φ (w391023 i j) * e j = _
    rw [w314262 φ w391023 (Matrix.of A) e f hA i, hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w595306, Matrix.one_mul]
  have w846707 : t ≠ 0 := by
    rw [← w225617 ht]
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  let ω' : Fin m → K := fun i => ω i * t ^ (-d i)
  have w696383 : ∀ i, ω' i = ∑ j, φ (Q i j) * f j := by
    intro i
    simp only [ω', w906309 i, Matrix.diagonal_mul, map_mul, map_zpow₀, hφ, w225617, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm, mul_assoc, ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
  have w325471 : ∀ i, f i = ∑ j, φ (Q⁻¹ i j) * ω' j := fun i => by
    rw [w314262 φ Q⁻¹ Q ω' f w696383 i, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr w307765), w177140]
  have w477261 : Submodule.span k⟮t⟯ (Set.range ω) = ⊤ := w971913 ht w162504 w682678 w963597
  refine ⟨ω, d, ⟨?_, w477261, fun x => ?_, fun x => ?_⟩⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank w477261.ge ?_
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he w162504.ge)]
  · refine (w664095 x).trans ((w446108 ht e x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (w446108 ht ω x).symm))
    · exact w169929 φ _ w682678 (fun i j => w293835.mpr ⟨P i j, rfl⟩) e ω w963597 x h
    · exact w169929 φ _ w391023 (fun i j => w293835.mpr ⟨P⁻¹ i j, rfl⟩) ω e (fun i => rfl) x h
  · refine (w945661 x).trans ((w920920 ht f x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (w920920 ht ω' x).symm))
    · exact w169929 φ _ Q⁻¹ (w809287 Q hQ w382668) f ω' w325471 x h
    · exact w169929 φ _ Q hQ ω' f w696383 x h

end w439130.w843312
