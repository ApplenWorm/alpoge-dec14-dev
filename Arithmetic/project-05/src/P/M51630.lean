module
public import P.M34214
public import P.M09178
public import P.M56140
public import P.M96793
public import P.M33429
public import P.M94570
public import P.M69208
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w514013 {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y w178794 = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim w178794 w972207) q) =
      aeval (y ∘ w972207) (w809924 θ q) := by
  rw [aeval_rename,
    w294349 θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim w178794 w972207) hy]
  rfl

private theorem w129523 {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ w618655.w673006 m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ w618655.w673006 m := by
      unfold w618655.w673006
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w053750 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {w316707 : Type} [Fintype w316707] {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ)
    (hD : w605312 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (w972207 : Fin (r + 1) → ι) (w178794 : ι)
    (hxc : ∀ l, x (w972207 l) = z l) (w272242 : x w178794 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (Z : v963597 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (w068361 : Z.o = o) (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l)))
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (w407988 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, v992012 (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w w407988 * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, v992012 (w618655.w673006 m) (P I)) ∧
      (∀ I, e (Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w w407988) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x w407988 ^ Z.n * w967475 ω z o (w636030 w) w972207 ν I := by
  classical
  have w840286 := hD.w849612
  choose q hqb hq using hD.w735085
  have w305698 : w w178794 = algebraMap k (MvPowerSeries T F) θ := by
    rw [w162378, w272242, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have w351557 : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim w178794 w972207) (q a o l)) =
      aeval (fun l' => w (w972207 l')) (ω.c a o l) := fun a l => by
    have h := w514013 θ w972207 w178794 w w305698 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim w178794 w972207) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [w514013 θ w972207 w178794 x w272242, hq, show x ∘ w972207 = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim w178794 w972207) (q (I i) o l) * N (ν s) (w972207 l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, v992012 (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := v992012.v078602 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        v992012.mul (v992012.mono hgm
          (v992012.rename (fun o' : Option (Fin (r + 1)) => o'.elim w178794 w972207) (hqb (I i) o l)))
          (hN (ν s) (w972207 l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact v992012.mono (by omega) hsum
    have w557112 := v992012.det (Q I) hentry
    rw [Fintype.card_fin] at w557112
    exact v992012.mono (w129523 hn) w557112
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w w407988) * e (Z.v489398 ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [w158374 Z ω e (fun l => w (w972207 l)) w654995 ν w070465, w068361, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, w351557]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.v489398 ω (I i) (Z.D s)))
      (A (aeval w w407988))
    rw [Fintype.card_fin] at hs
    rw [show Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.v489398 ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * w636030 w (ν s) (w972207 l)) (aeval x w407988)
    rw [Fintype.card_fin] at hs
    rw [w967475, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← w053570 x w hw0 w407988 _ (ν s) (w972207 l) (hDN _ _)]
    ring

end w387988.w607049.w782690
