module
public import P.M70657
import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

private theorem w814784 {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w002415 {σ : Type} (e : ℕ) : v992012 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := w439130.w966260.w930355.w775602 (σ := σ)
  unfold w439130.w966260.w930355.w526300 at h
  rw [h]
  exact Nat.one_le_two_pow

private theorem w248387 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 e P)
    (hQ : v992012 e' Q) : v992012 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := w439130.w966260.w930355.w748342 P Q
  unfold w439130.w966260.w930355.w526300 at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

private theorem w266155 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 e P) (k : ℕ) :
    v992012 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := w439130.w966260.w930355.w473754 P k
  unfold w439130.w966260.w930355.w526300 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem w284832 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : v992012 g H) (k : ℕ) : v992012 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem w468602 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem w847821 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem w124967 : w774416 := by
  intro E g a ⟨H, w152520, w954584, w627908⟩
  set P := optionEquivLeft ℤ E.τ H with w799076
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ E.τ).injective).2 w152520
  have hPa : P.eval₂ (aeval E.y).toRingHom a = 0 := by
    rw [w799076, w468602]
    exact w627908
  have w795580 : P.natDegree ≤ g := by
    rw [w799076, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans w954584.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at hPa
    refine w847821 E.indep (fun hc => hP0 ?_) hPa
    rw [hC, hc, map_zero]
  have hc0 : aeval E.y P.leadingCoeff ≠ 0 :=
    w847821 E.indep (Polynomial.leadingCoeff_ne_zero.2 hP0)
  refine ⟨P.leadingCoeff, P.integralNormalization, w284832 w954584 _, hc0,
    Polynomial.monic_integralNormalization hP0, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_integralNormalization]
    exact w795580.trans (Nat.le_mul_self g)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact w002415 _
    · have h := w248387 (w284832 w954584 k)
        (w266155 (w284832 w954584 P.natDegree) (P.natDegree - 1 - k))
      refine w814784 ?_ h
      have ht : (P.natDegree - 1 - k) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - k) * g = ((P.natDegree - 1 - k) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  · have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (aeval E.y).toRingHom a
    rw [hPa, mul_zero] at h
    exact h

end w439130.V.w618655.v074912
