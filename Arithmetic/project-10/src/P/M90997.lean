import P.M68762

noncomputable section
namespace w439130.D
open Polynomial

theorem w508228 {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem w726886 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ w601201 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (w601201 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + w601201 p a N := by
  zify [hN, hD]
  simp only [w601201]
  push_cast
  ring

theorem w551466 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ w601201 p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + w601201 p a N) :
    p * (a * (N - 1) * (N - 1)) + (w601201 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + w601201 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [w601201]
  push_cast
  ring

theorem w167840 (h0 : w399559)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (w387038 F)[X]}, w042895 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (v163401 G H).IsHomogeneous (N * w)) : w840739 := by
  intro p _ K _ _ _ a N w486039 C0 b hL _ hA q qs w020806 R R' w188411 w898539 hq hqs hqt
  obtain ⟨α, β, lam, w730030⟩ := hL.data
  have w365541 := w730030.form
  have w771217 := hL.hom
  have hw1 := hL.w247127
  obtain ⟨w350689, hN2, hmonic, w795580, hwG, -, -, w433292, hwb, w110032, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, w081924, hmono, hdt, w197245, w157548, w524708, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have w580543 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have w129490 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have w203289 : (a + 1) * p ≤ w601201 p a N := by
    simp only [w601201]
    nlinarith
  have w287449 : 2 * p ≤ w601201 p a N := by
    simp only [w601201]
    nlinarith
  have w692944 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have w392273 := w726886 hN1 w203289
  have w053075 : 2 * p ≤ p * (a * N * (N - 1)) + w601201 p a N := by omega
  have w896231 := w551466 hN1 w580543 w203289 w053075
  have w588374 := w508228 (a := a) hN1
  simp only [w276576]
  unfold w943200 at w898539
  generalize w112793 : w486039.map (MvPolynomial.map (w933866 (p := p) (K := K))) = w517287 at *
  generalize hG : w308761 w517287 = G at *
  generalize hc : w836335 C0 = c at *
  generalize hΔ : w940678 (v163401 w517287 (derivative w517287)) = Δ at *
  generalize hD : w601201 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize w758808 : a * (N - 1) * (N - 1) = w779527 at *
  generalize hk : w456038 p N = k at *
  have w073075 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans w692944 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have w697631 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → w654877 a n u → w654877 a m u := fun h hu => h ▸ hu
  have w858843 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → w654877 a n u → w654877 a m u := fun h hu => hmono _ _ _ h hu
  have w933627 : ∀ {n m : ℕ} {u v : K[X][X]}, w654877 a n u → w654877 a m v → w654877 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu w573381 => w697631 (by push_cast; ring) (hmul _ _ _ _ hu w573381)
  have w334863 : ∀ {n : ℕ} {u v : K[X][X]}, w654877 a n u → w654877 a n v → w654877 a n (u - v) :=
    fun hu w573381 => (w081924 _ _ _ hu w573381).2
  have w970347 : w654877 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have w630031 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), w654877 a n u → w654877 a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using w970347
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w933627 ih hu
  have w205545 : w654877 a ((D - (a + 1) * p : ℕ) : ℤ) qs := w697631 (by push_cast [Nat.cast_sub w203289]; ring) hqs
  have w883191 : w654877 a ((D - 2 * p : ℕ) : ℤ) w020806 := w697631 (by push_cast [Nat.cast_sub w287449]; ring) hqt
  have w369194 : w654877 a (w779527 : ℕ) b := w697631 (by rw [← w758808]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have w133564 : w654877 a ((p * (a * N) : ℕ) : ℤ) c := w697631 (by push_cast; ring) hwc
  have w495959 : w654877 a ((a * N : ℕ) : ℤ) G := w697631 (by push_cast; ring) hwG
  have w469849 : w654877 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    w697631 (by push_cast [Nat.cast_sub w129490]; ring) (w197245 _ _ w495959)
  have w436790 : w654877 a ((a * N - 1 : ℕ) : ℤ) (v409239 G) :=
    w697631 (by push_cast [Nat.cast_sub w580543]; ring) (hdt _ _ w495959)
  have w006960 : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at w433292
    omega
  have w730101 : w654877 a (δ : ℕ) (C Δ) := by
    have h' := (w524708 ((0 : ℕ) : ℤ) Δ 1 w006960).2 w970347
    rw [mul_one, w433292] at h'
    exact w697631 (by simp) h'
  have w532320 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have w266954 : w654877 a ((p * δ + D : ℕ) : ℤ) R := by
    refine w858843 ?_ w898539.1
    push_cast
    linarith
  have w838575 : w654877 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine w858843 ?_ w898539.2
    push_cast [Nat.cast_sub w053075]
    linarith
  obtain ⟨hb1, w058245⟩ := w110032
  have w928910 : w654877 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : w654877 a (δ : ℕ) (C Δ - b * derivative G) := w334863 w730101 (w697631 (by rw [w588374]) (w933627 w369194 w469849))
    have h' := (w157548 N _ G _ hmonic w795580 hwG hnum).2
    rw [w058245, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub w692944]; ring) h'
  obtain ⟨h1, w420040⟩ := w188411.1
  have w130104 : w654877 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : w654877 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact w933627 (w630031 p w730101) hq
    have t2 : w654877 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      w858843 (by rw [← w392273]; push_cast; linarith) (w933627 (w933627 (w630031 p w369194) w133564) w205545)
    have h' := (w157548 N _ G _ hmonic w795580 hwG (w334863 (w334863 t1 t2) w266954)).2
    rw [w420040, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub (le_trans w073075 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, w004599⟩ := w188411.2
  have w499687 : w654877 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : w654877 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * w020806) := by
      rw [C_pow]
      exact w697631 (by congr 1; omega) (w933627 (w630031 p w730101) w883191)
    have t2 : w654877 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * v409239 G ^ p * qs) :=
      w697631 (by rw [← w896231]; push_cast; ring) (w933627 (w933627 (w630031 p w369194) (w630031 p w436790)) w205545)
    have h' := (w157548 N _ G _ hmonic w795580 hwG (w334863 (w334863 t1 t2) w838575)).2
    rw [w004599, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub w073075]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : w288981 a (a * N) w517287 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [w365541.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact w365541.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [w365541.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have w337547 := hCF.v367928
  have w171847 := hCF.w269440
  have w486996 : (v163401 w517287 (derivative w517287)).IsHomogeneous δ := by
    have h' := hres w365541 w337547.1 w337547.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [w129490, hN1]; ring] at h'
  have w997609 := w000760 hCF
  have w537358 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1 =
      ∑ j, w330585 K (MvPolynomial.pderiv j (w925569 w517287) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0 := by
    rw [hw1, w973925, w112793]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (w330585 K (w925569 w517287)) =
        ξ (0, 0) ^ (a * N) * w672347 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (w330585 K (MvPolynomial.pderiv 1 (w925569 w517287))) =
        ξ (0, 0) ^ (a * N - a) * w672347 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (w330585 K (MvPolynomial.pderiv 2 (w925569 w517287))) =
        ξ (0, 0) ^ (a * N - 1) * w672347 (v409239 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (w330585 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * w672347 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [w652034 hCF ξ hx, hG]
    · rw [w636325, w652034 w337547 ξ hx, w873025, hG]
    · rw [w578474, w652034 w171847 ξ hx, w138310, hG]
    · rw [w154068 w771217 ξ hx, hc]
    · rw [w567526 w486996 ξ hx, hΔ]
  have w214820 : w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) -
      w662726 a w779527 b * w330585 K (MvPolynomial.pderiv 1 (w925569 w517287)) = w330585 K (w925569 w517287) * w662726 a (δ - a * N) hb1 := by
    apply w439190 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, w445233, -, -, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w672347 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w058245
    simp only [w062594, w753543, w058905] at w718637
    rw [map_sub, map_mul, map_mul, w534402, w445233, e0, w044560 w369194 ξ hx, w044560 w928910 ξ hx]
    have w456038 : ξ (0, 0) ^ w779527 * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, w588374]
    have w475049 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' w692944]
    linear_combination ξ (0, 0) ^ δ * w718637 -
      (w672347 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w456038 -
      (w672347 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w475049
  have hB1 : w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) ^ p * w662726 a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * w662726 a w779527 b ^ p * w662726 a (D - (a + 1) * p) qs * w330585 K C0 -
      w662726 a (p * δ + D) R = w330585 K (w925569 w517287) * w662726 a (p * δ + D - a * N) h1 := by
    apply w439190 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, w164545, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w672347 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w420040
    simp only [w062594, w753543, w601437, w058905, Polynomial.eval_pow] at w718637
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [w534402, e0, w164545, w044560 hq ξ hx, w044560 w369194 ξ hx, w044560 w205545 ξ hx, w044560 w266954 ξ hx,
      w044560 w130104 ξ hx]
    have w456038 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have w475049 : ξ (0, 0) ^ p * (ξ (0, 0) ^ w779527) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← w392273]
      ring
    have w303567 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * w718637 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * w672347 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w456038 -
      (w672347 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        w672347 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w475049 -
      (w672347 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w303567
  have w347809 : w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) ^ p * w662726 a (D - 2 * p) w020806 -
      w662726 a w779527 b ^ p * w662726 a (D - (a + 1) * p) qs * w330585 K (MvPolynomial.pderiv 2 (w925569 w517287)) ^ p -
      w662726 a (p * δ + D - 2 * p) R' = w330585 K (w925569 w517287) * w662726 a (p * δ + D - 2 * p - a * N) h2 := by
    apply w439190 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, w337609, -, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w672347 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w004599
    simp only [w062594, w753543, w601437, w058905, Polynomial.eval_pow] at w718637
    simp only [map_sub, map_mul, map_pow]
    rw [w534402, e0, w337609, w044560 w883191 ξ hx, w044560 w369194 ξ hx, w044560 w205545 ξ hx, w044560 w838575 ξ hx,
      w044560 w499687 ξ hx]
    have w456038 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have w475049 : (ξ (0, 0) ^ w779527) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← w896231]
      ring
    have w303567 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * w718637 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * w672347 w020806 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w456038 -
      (w672347 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        w672347 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 (v409239 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * w475049 -
      (w672347 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        w672347 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * w303567
  have w561437 : w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) ^ p = w662726 a w779527 b ^ p * w330585 K (MvPolynomial.pderiv 1 (w925569 w517287)) ^ p + w330585 K (w925569 w517287) ^ p * w662726 a (δ - a * N) hb1 ^ p := by
    rw [show w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) = w662726 a w779527 b * w330585 K (MvPolynomial.pderiv 1 (w925569 w517287)) + w330585 K (w925569 w517287) * w662726 a (δ - a * N) hb1 by linear_combination w214820, add_pow_char, mul_pow, mul_pow]
  have w462166 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1 - w330585 K (MvPolynomial.pderiv 1 (w925569 w517287)) ^ p * w841735 p a - w330585 K (MvPolynomial.pderiv 2 (w925569 w517287)) ^ p * v999912 p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * w330585 K C0 =
      ((a * N : ℕ) : w101995 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * w330585 K (w925569 w517287) ^ p := by
    rw [w537358]
    exact w403090 C0 w997609
  have key : w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287))) ^ p * (w662726 a D q + w662726 a (D - (a + 1) * p) qs * w841735 p a + w662726 a (D - 2 * p) w020806 * v999912 p) =
      w662726 a (p * δ + D) R + w662726 a (p * δ + D - 2 * p) R' * v999912 p + w330585 K (w925569 w517287) * (w662726 a (p * δ + D - a * N) h1 + w662726 a (p * δ + D - 2 * p - a * N) h2 * v999912 p) +
      w330585 K (w925569 w517287) ^ p * (w662726 a (δ - a * N) hb1 ^ p * w662726 a (D - (a + 1) * p) qs * w841735 p a - ((a * N : ℕ) : w101995 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * w662726 a w779527 b ^ p * w662726 a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * w662726 a w779527 b ^ p * w662726 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + v999912 p * w347809 + (w662726 a (D - (a + 1) * p) qs * w841735 p a) * w561437 - (w662726 a w779527 b ^ p * w662726 a (D - (a + 1) * p) qs) * w462166
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : w101995 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (w231367 a p) m →
        φ.IsWeightedHomogeneous (w231367 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : w101995 K) ^ n).IsWeightedHomogeneous (w231367 a p) (n * w231367 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (w231367 a p) v).pow n
    have w775492 : (MvPolynomial.C (a : K) : w101995 K) = (a : w101995 K) := map_natCast _ _
    have hS1 : (w841735 p a : w101995 K).IsWeightedHomogeneous (w231367 a p) (p + p * a) := by
      rw [w841735, ← w775492, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : w101995 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : w101995 K)]
      exact (wt (by simp [w231367, w850106]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [w231367, w850106] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (w231367 a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have w857782 : (v999912 p : w101995 K).IsWeightedHomogeneous (w231367 a p) (2 * p) := by
      rw [v999912, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : w101995 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : w101995 K)]
      exact (wt (by simp [w231367, w850106] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [w231367, w850106] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((w811418 p w205545).mul hS1)
    have w694113 := wt (n := D) (by omega) ((w811418 p w883191).mul w857782)
    exact ((w811418 p hq).add e2).add w694113
  ·
    obtain ⟨A1, hA1⟩ := w339813 w898539.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := w339813 w898539.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub w053075]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), w330585 K (w925569 w517287), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have w378190 : w330585 K (w925569 w517287) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), w330585 K (w925569 w517287), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have w731130 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), w330585 K (w925569 w517287), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ w378190))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ w378190 p hp0))) (Ideal.mul_mem_right _ _ w731130)
  ·
    intro ξ w269230 w546144 hx _ w181890 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, w269230, w546144, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [w044560 w266954 ξ hx, w044560 w838575 ξ hx] at hk'
    apply w181890
    have w966046 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have w824431 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [w824431] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * w672347 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        w672347 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (v999912 p)) = 0 := by
      linear_combination -hk'
    have w911673 := (mul_eq_zero.mp h5).resolve_left w966046
    field_simp
    linear_combination w911673

end w439130.D
