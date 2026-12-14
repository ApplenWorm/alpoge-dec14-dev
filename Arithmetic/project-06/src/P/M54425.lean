import P.M74363
import P.M04365
import P.M33800

noncomputable section
namespace w439130.w660845
open NumberField Polynomial w768123

namespace w087107

theorem w530344 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : v088177 a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    w225675 G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.w818123 (w768123.w475112 a N G) (w768123.w475112 a N H)) := by
  have h := D.w662468 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (w277704 hG).monic
    (w768123.w475112 a N H)
  have w659517 : (w768123.w475112 a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    w945620 hG.deg.le hG.wt
  have w239445 : (w768123.w475112 a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := w945620 hH hc
  rw [w659517, w239445] at h
  exact h.symm

theorem w084265 {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : v088177 a N G)
    (H : (𝓞 F)[X][X]) : (D.w818123 (w768123.w475112 a N G) (w768123.w475112 a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have w428092 := D.w662468 (MvPolynomial.map (algebraMap (𝓞 F) F)) (w277704 hG).monic (w768123.w475112 a N H)
  rw [w719305, w719305] at w428092
  have w927910 := w277704 (hG.map (algebraMap (𝓞 F) F))
  have hres := D.w125007 (w := a * N) (⟨w927910.monic, w927910.deg, w927910.hom⟩ : D.w042895 a N _)
    (H := w768123.w475112 a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact w345788 a N _ i)
    (fun i hi => by
      rw [w262318]
      split_ifs with w999028
      · exact absurd (Nat.mul_le_mul_left a w999028) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.w818123 (w768123.w475112 a N G) (w768123.w475112 a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.w818123, w428092] at h2
  exact h2

def w194112 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem w666505 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (w194112 a N d : ℝ) ≤ v929462 a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have w226332 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : w194112 a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc w194112 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold v929462
  exact_mod_cast h

end w087107

open w087107 in
theorem w743018 (hres : D.w452964 w194112) : w087107 := by
  intro a N F _ _ w452882 H Λ ha hN w498175 hH hc w489823 w689696
  have hΛ : 0 ≤ Λ := w489823.v479103
  have hP := w084265 w498175 H
  have hcoeff : ∀ j, (w225675 w452882 H).coeff j = (D.w818123 (w768123.w475112 a N w452882) (w768123.w475112 a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [w530344 w498175 hH hc]
    exact w727814 hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra w713276
    have hw := hP w713276
    rw [w439130.D.w702048] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (w768123.w475112 a N w452882) (w768123.w475112 a N H) Λ hΛ
      (w277704 w498175) (w520684 a N H)
      (fun i => (w345788 a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (w489823.w475112 a N) (w689696.w475112 a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (w194112 a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (w666505 ha hN) (by linarith))

end w439130.w660845
