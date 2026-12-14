import P.M83091
import P.M31080
import P.M01870

noncomputable section
namespace w403962.w897473
open Polynomial

section
variable {K : Type} [Field K]

private theorem w617409 {G : K[X][X]} {t0 s0 : K} (h0 : w640416 G t0 s0 = 0)
    (u : K[X][X]) : w640416 (u %ₘ G) t0 s0 = w640416 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [w640416, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem w660772.v439107 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs w020806 R R' : K[X][X]} (h : w660772 p G b c Δ q qs w020806 R R') :
    w660772 p G b c Δ q qs w020806 (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem w883142 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem w995181 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    w476273 a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have w999028 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have w795580 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left w999028 (Int.natCast_nonneg a)]

private theorem w219763 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem w837325 {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ w357067 : K[X][X], G ∣ C h - H * w357067 := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := w219763 (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨w357067, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨w357067, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem w476273.w780761 {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : w476273 a n u) (hG : w476273 a (a * N) G) :
    w476273 a (n + a * N - a - 1) (w780761 G u) :=
  w476273.v121055 ((hG.w264976.mul hu.w395097).mono (by linarith))
    ((hG.w395097.mul hu.w264976).mono (by linarith))

private theorem w090932 {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : w476273 a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (w512847 : w476273 a n Z) : w476273 a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (w476273.w925325 hG hN hwG w512847).1
  rw [← e] at hw
  exact (w476273.w026871 hh).mp (hw.mono (by linarith))

end

theorem w706829 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : w193718 p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (w736210 : w640416 G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs w020806 R R' : K[X][X], w660772 p G b c Δ q qs w020806 R R' ∧
      w532386 p a N (w845526 p N : ℤ) R R' ∧
      w640416 R t0 s0 + w640416 R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, w020806, R, R', hrep, ⟨w447218, w248190⟩, hR'⟩ := w890505 hA hp
  have w350689 : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((w845526 p N + 2 * a * N : ℕ) : ℤ) =
      w845526 p N + 2 * a * N := by push_cast; ring
  rw [hk] at w447218 w248190
  have w764202 : w476273 a ((p - 1 : ℕ) : ℤ) (w556010 p : K[X][X]) := by
    have := w476273.w795537 (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have w561710 := (w447218.w780761 hA.w344710).v121055
    (((hA.w344710.w264976.mul w764202).mul w248190).mono (by linarith))
  have w298907 := w248190.w780761 hA.w344710
  have w389067 := hrep.w780761 hA
  obtain ⟨h, hh, w357067, hHs⟩ := w837325 hA.monic hA.irreducible
    (w469013 hA hp hR')
  have w417284 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have w795580 (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic w417284
  obtain ⟨m1, w288486, hA1, w653026⟩ :=
    w883142 h ((C (Δ ^ p) * w357067 * R') %ₘ G)
  obtain ⟨w066881, w468430, hA2, w337119⟩ :=
    w883142 h ((-(C (Δ ^ p) * w357067 * w780761 G R')) %ₘ G)
  have w484248 := w995181 (a := a) hh (w795580 _) w653026
  have w684087 := w995181 (a := a) hh (w795580 _) w337119
  have d1 : G ∣ C h * m1 + w288486 - C (Δ ^ p) * w357067 * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * w066881 + w468430 + C (Δ ^ p) * w357067 * w780761 G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * w357067 * w780761 G R')) G
  have w575353 := ((w847891.add (w389067.v731108 (-m1))).add (hrep.v731108 (-w066881))).v439107
  set w381662 := w780761 G R - derivative G * w556010 p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * w381662 + -w066881 * R) - (w288486 * w381662 + w468430 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 w381662)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have w399664 : G ∣ C h * (0 + -m1 * w780761 G R' + -w066881 * R') -
      (w288486 * w780761 G R' + w468430 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (w780761 G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have w305524 := w090932 hA.monic hA.natDegree_eq hA.w344710 hh dX
    ((w484248.mul w561710).add ((w684087.mul w447218).mono (by linarith)))
  have w828434 := w090932 hA.monic hA.natDegree_eq hA.w344710 hh w399664
    ((w484248.mul w298907).add ((w684087.mul w248190).mono (by linarith)))
  by_cases w573381 : w640416 R t0 s0 + w640416 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, w020806, R, R', hrep, ⟨w447218.mono (by linarith), w248190.mono (by linarith)⟩, w573381⟩
  by_cases w672845 : w640416 w381662 t0 s0 + w640416 (w780761 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, w389067, ⟨w561710.mono (by linarith), w298907.mono (by linarith)⟩, w672845⟩
  refine ⟨_, _, _, _, _, w575353, ⟨w305524.mono (by linarith), w828434.mono (by linarith)⟩, ?_⟩
  rw [w617409 w736210, w617409 w736210]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [w640416, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz w573381 w672845
  linear_combination hz + ((m1.eval (C s0)).eval t0) * w672845 + ((w066881.eval (C s0)).eval t0) * w573381

end w403962.w897473
