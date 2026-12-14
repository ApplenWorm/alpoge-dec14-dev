import P.M27105
import P.M41066
import P.M51868
import P.M93981

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

section

def w722248 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def w713290 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * w722248 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * w722248 a N + 3)

end

section w991617
variable {F : Type} [Field F] [NumberField F]

private theorem w645323 {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : w603371 a N w452882) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative w452882).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [w970786, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := w721728 (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [w133091 ((i : F)       + 1) (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F),
      w344235 (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show w452882.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), w016771]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem w210230 {a N : ℕ}
    {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w603371 a N w452882) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (w605702 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((w800221 w452882 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have w055743 : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (w452882.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (w452882.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, w432915]
      exact w055743
    have w795580 := w198534 hG i (MvPolynomial.mem_support_iff.2 hc)
    have w062960 : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at w795580 ⊢ <;> omega
    have w578897 := w721728 (F := F) (m k + 1)
    push_cast at w578897 ⊢
    linarith [w133091 (γ : F)
        ((((w452882.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      w133091 (((w452882.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      w344235 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (w452882.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := w929793 (w605702.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := w044210 lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (w452882.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with w573381
    · rw [mul_comm (w452882.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := w721728 (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [w133091 ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((w452882.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          w133091 ((i : F) + 1) (((w452882.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, w344235 (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show w452882.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), w016771]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [w432915]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [w791187]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := w306361 (by positivity) (w306361 w055743 h0 h1) hL
  linarith

end w991617

private theorem w010386 {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (w357832 G H) =
      v163401 (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  w262859 _ _ f G H hG

theorem w743438 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      w603371 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w439130.v023688 E ≤ (w713290 w579948) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E →
            w231904 a N d < p →
          ∀ h : w387038 (w702044 p), h ∣ v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) →
            h ∣ v163401 (w200149 σ w452882) (w900527 (w200149 σ w452882) (w186276 (σ α₁)) (w186276 (σ
                β₁)) (w359168.map
              (w186276.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  classical
  set cr := w579948 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := w357832 w452882 (derivative w452882)
  set Φ := w357832 w452882 (w800221 w452882 α₁ β₁ w359168)
  have w837531 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      v163401 (w452882.map (MvPolynomial.map f)) (derivative (w452882.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [w010386 f w736285.monic, Polynomial.derivative_map]
  have w723234 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      v163401 (w452882.map (MvPolynomial.map f))
        (w900527 (w452882.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f w359168)) := by
    intro K _ f
    rw [w010386 f w736285.monic, w201987]
    rfl
  have w074095 := w837531 F (algebraMap (𝓞 F) F)
  have w866731 := w723234 F (algebraMap (𝓞 F) F)
  have w979463 := hD ▸ w560924 w166841.form
  have w796297 := he ▸ w450414 w166841.form w166841.a1 w166841.w605702 (α₁ : F) (β₁ : F)
  have w594103 : Δ.IsHomogeneous D := w366945 hinj (w074095 ▸ w979463)
  have w332689 : Φ.IsHomogeneous e := w366945 hinj (w866731 ▸ w796297)
  have w605702 : w359168.IsHomogeneous (a - 1) := w366945 hinj w166841.w605702
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have w262360 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have w468168 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [w344235 i m]
  have w625713 := w196766 a N d F hd w452882 (derivative w452882) L w262360 w736285
    ((Polynomial.natDegree_derivative_le w452882).trans (by rw [w736285.natDegree_eq]; omega))
    (fun i => (w710145 w736285 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    w468168 (fun i m => by linarith [w645323 w736285 hΛ w344235 i m])
  have w607915 := w196766 a N d F hd w452882 (w800221 w452882 α₁ β₁ w359168) L
    w262360 w736285
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      w303007 w736285 hi.le)
    (fun i => (w906552 w736285 w166841.a1 w605702 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    w468168 (fun i m => w210230 w736285 w166841.a1 w605702 hΛ w344235 w811571 w690522 w005232 i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have w308160 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((w403962.w295700 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := w898974 hP k
    exact hm ▸ hb m
  set A := w947286 e D (w403962.w295700 Δ) (w403962.w295700 Φ)
  have w914168 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, w947286, Matrix.of_apply, w845157, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w594103 w625713 _
      · rw [w432915]
        exact w308160
    | right j =>
      simp only [A, w947286, Matrix.of_apply, w845157, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w332689 w607915 _
      · rw [w432915]
        exact w308160
  obtain ⟨E₁, w371426, w813480, w892445⟩ := w699356 d F hd (e + D) (e + D) A l w308160 w914168
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (w403962.w295700 Δ).coeff D
  obtain ⟨E₂, w463963, w727542, w206543⟩ :=
    w699356 d F hd 1 1 A₀ l w308160 (fun _ _ => hentry _ _ w594103 w625713 D)
  refine ⟨E₁ * E₂, mul_ne_zero w371426 w463963, ?_, ?_⟩
  ·
    have hS : w722248 a N = e + D := by rw [w722248, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have w448414 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have w646646 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have w502370 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have w203211 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : w439130.v023688 E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      w813480.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : w439130.v023688 E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      w727542.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((w713290 w579948 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [w713290, hS, C, cr]
      push_cast
      ring
    calc w439130.v023688 (E₁ * E₂) ≤ w439130.v023688 E₁ + w439130.v023688 E₂ := w939210 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((w713290 w579948 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ w772245 _ h w420040 w004599
    set φp : 𝓞 F →+* w702044 p := w186276.comp σ
    have w655835 : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : w702044 p) ≠ 0 := fun E hE h0 =>
      w772245 (((CharP.intCast_eq_zero_iff (w702044 p) p E).1 h0).trans hE)
    have w874692 : MvPolynomial.map φp Δ = v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) := by
      rw [w050614]
      exact w837531 (w702044 p) φp
    have w877308 : MvPolynomial.map φp Φ = v163401 (w200149 σ w452882)
        (w900527 (w200149 σ w452882) (w186276 (σ α₁)) (w186276 (σ β₁)) (w359168.map
                 (w186276.comp σ))) := by
      rw [w050614]
      exact w723234 (w702044 p) φp
    rw [← w874692] at w420040
    rw [← w877308] at w004599
    have w315597 := w594103.map φp
    have w603726 := w332689.map φp
    have hcF : (w403962.w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882)))).coeff D ≠
        0 := by
      rwa [← w199869 w979463]
    have w768116 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [w199869 w315597, ← w582037, Polynomial.coeff_map]
      intro h0
      have hr := w206543 (w702044 p) φp (w655835 E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, w582037, w074095] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have w742940 : w403962.w295700 (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply w768116
      rw [w199869 w315597, h0, Polynomial.coeff_zero]
    have w578897 := w826164 w315597 w768116 w420040
    have hD1 := w257917 (e := e)
      ((w077864 _).trans w315597.totalDegree_le) w742940
      ((w077864 _).trans w603726.totalDegree_le) (map_dvd w403962.w295700 w420040)
      (map_dvd w403962.w295700 w004599)
    have w626069 : A.map φp = w947286 e D (w403962.w295700 (MvPolynomial.map φp Δ))
        (w403962.w295700 (MvPolynomial.map φp Φ)) := by
      rw [w845592, w582037, w582037]
    have hAF : A.map (algebraMap (𝓞 F) F) = w947286 e D
        (w403962.w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))))
        (w403962.w295700 (v163401 (w569867 w452882) (w900527 (w569867 w452882) (α₁ : F) (β₁ : F)
          (w359168.map (algebraMap (𝓞 F) F))))) := by
      rw [w845592, w582037, w582037, w074095, w866731]
    have w169848 : w403962.w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have w750152 := w444649 (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((w077864 _).trans w979463.totalDegree_le) hcF) w169848
      ((w077864 _).trans w796297.totalDegree_le)
    have hC := w598669 w979463 w796297 w166841.R w169848
    have hrank := w892445 (w702044 p) φp (w655835 E₁ (dvd_mul_right _ _))
    rw [w626069, hAF] at hrank
    omega

end w403962.w897473
