module
public import P.M63513
public import P.M41602
public import P.M53656
public import P.M57812

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]

omit [IsAlgClosed k] [w523590 k L] in
theorem v921748.w620740 (P : v921748 k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.v121985 (f / g) = P.v121985 f - P.v121985 g := by
  rw [div_eq_mul_inv, P.v232594 hf (inv_ne_zero hg), ← zpow_neg_one, v921748.w674486]
  ring

omit [IsAlgClosed k] [w523590 k L] in
theorem v921748.v182947 (P : v921748 k L) (f : L) (m : ℕ) : P.v121985 (f ^ m) = m * P.v121985 f := by
  rw [← zpow_natCast, v921748.w674486]

omit [IsAlgClosed k] [w523590 k L] in
theorem w027250 {D : w385141 k L} (hD : 0 ≤ D) (P : v921748 k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem w275151 {D : w385141 k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ w169090 D) (P : v921748 k L) :
    P.v121985 f ≤ D.degree := by
  have h0 := w027250 ((w756711 hf).1 h) P
  rw [map_add, w559978, zero_add, Finsupp.add_apply, w042603] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem w740010 {x y : L} (hx : Transcendental k x) (hy : y ∈ w169090 (w269440 k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : w856334 m q) (h0 : aevalAeval x y q ≠ 0) (P : v921748 k L) :
    P.v121985 (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := w275151 (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (w749013 hx.ne_zero hy hq) P
  rwa [map_zsmul, w674317 hx, smul_eq_mul] at h

theorem w182260 {A : w385141 k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : w788771 A s G)
    (h' : w788771 A s' G') {P : v921748 k L} (hP : w966096 (w125730 s) (w949413 s) G P)
    (hP' : w966096 (w125730 s') (w949413 s') G' P) :
    P.1 (aevalAeval (w125730 s) (w949413 s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (w125730 s) (w949413 s) (derivative G)) ^ 2 * w093574 k (w125730 s) (w125730 s')) = 1 := by
  have e0 := (h.w709603 P).1 hP.1
  have w235375 := (h'.w709603 P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, w235375]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.w346957
  have w974988 := h'.w346957
  have w802905 := hP.w098695 h.w284285.monic h.w284285.aeval_eq_zero h.w284285.w477668
  have w538570 := hP'.w098695 h'.w284285.monic h'.w284285.aeval_eq_zero h'.w284285.w477668
  have u1 := right_ne_zero_of_mul_eq_one (w443745 hsep P)
  have w780697 := right_ne_zero_of_mul_eq_one (w443745 w974988 P)
  have hc := w534764 (w847504 P) hsep (w125730 s')
  have w713276 : w093574 k (w125730 s) (w125730 s') ≠ 0 := fun h0 => w780697 (by rw [hc, h0, mul_zero])
  have ho := P.v232594 u1 w713276
  rw [← hc] at ho
  unfold w084503 at w802905 w538570
  have hd : P.1 (w093574 k (w125730 s) (w125730 s')) = 1 := by
    rw [P.w719894 w713276, show P.v121985 (w093574 k (w125730 s) (w125730 s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [w523590 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem w234363 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (w573381 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, w693447⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at w573381
  exact isIntegral_trans v ⟨q, w693447, w573381⟩

theorem w367191 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : v921748 k L, 0 ≤ P.v121985 (algebraMap K L z) → 0 ≤ P.v121985 (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (v844292 (w798476 k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    w234363
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end w439130.w250134
