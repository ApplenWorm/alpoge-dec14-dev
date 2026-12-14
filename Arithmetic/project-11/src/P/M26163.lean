import P.M02211
import P.M52566
import P.M51297

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

private theorem w210095 {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem w786404 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    w218196 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (w218196 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + w218196 p a N := by
  zify [hN, hD]
  simp only [w218196]
  push_cast
  ring

private theorem w549393 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ w218196 p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        w218196 p a N) :
    p * (a * (N - 1) * (N - 1)) + (w218196 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + w218196 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [w218196]
  push_cast
  ring

theorem w902490 : w897473.w840739 := by
  intro p _ K _ _ _ a N w486039 C0 b hL _ hA q qs w020806 R R' w188411 w898539 hq hqs hqt
  obtain ⟨α, β, lam, w730030⟩ := hL.w622568
  have w365541 := w730030.w981559
  obtain ⟨w350689, hN2, hmonic, w795580, hwG, -, -, w433292, hwb, w110032, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, w081924, hmono, hdt, w197245, w157548, w524708, -⟩ := w897473.w863053 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have w580543 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have w129490 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have w203289 : (a + 1) * p ≤ w218196 p a N :=
      by simp only [w218196]; nlinarith
  have w287449 : 2 * p ≤ w218196 p a N := by simp only [w218196]; nlinarith
  have w692944 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have w392273 := w786404 hN1 w203289
  have w053075 : 2 * p ≤ p * (a * N * (N - 1)) + w218196 p a N := by omega
  have w896231 := w549393 hN1 w580543 w203289 w053075
  have w588374 := w210095 (a := a) hN1
  simp only [w534477]
  unfold w532386 at w898539
  generalize w112793 : w486039.map (MvPolynomial.map (w186276 (p := p) (K := K))) = w517287 at *
  generalize hG : w897473.w295700 w517287 = G at *
  generalize hc : w087833 C0 = c at *
  generalize hΔ : w206176 (v163401 w517287 (derivative w517287)) = Δ at *
  generalize hD : w218196 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize w758808 : a * (N - 1) * (N - 1) = w779527 at *
  generalize hk : w845526 p N = k at *
  have w073075 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans w692944 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have w697631 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → w476273 a n u → w476273 a m u :=
      fun h hu => h ▸ hu
  have w858843 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → w476273 a n u → w476273 a m u :=
    fun h hu => hmono _ _ _ h hu
  have w933627 : ∀ {n m : ℕ} {u v : K[X][X]}, w476273 a n u → w476273 a m v →
      w476273 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu w573381 => w697631 (by push_cast; ring) (hmul _ _ _ _ hu w573381)
  have w334863 : ∀ {n : ℕ} {u v : K[X][X]}, w476273 a n u → w476273 a n v → w476273 a n (u - v) :=
    fun hu w573381 => (w081924 _ _ _ hu w573381).2
  have w970347 : w476273 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have w630031 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), w476273 a n u → w476273 a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using w970347
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w933627 ih hu
  have w205545 : w476273 a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    w697631 (by push_cast [Nat.cast_sub w203289]; ring) hqs
  have w883191 : w476273 a ((D - 2 * p : ℕ) : ℤ) w020806 := w697631
      (by push_cast [Nat.cast_sub w287449]; ring) hqt
  have w369194 : w476273 a (w779527 : ℕ) b := w697631 (by rw [← w758808]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have w133564 : w476273 a ((p * (a * N) : ℕ) : ℤ) c := w697631 (by push_cast; ring) hwc
  have w495959 : w476273 a ((a * N : ℕ) : ℤ) G := w697631 (by push_cast; ring) hwG
  have w469849 : w476273 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    w697631 (by push_cast [Nat.cast_sub w129490]; ring) (w197245 _ _ w495959)
  have w436790 : w476273 a ((a * N - 1 : ℕ) : ℤ) (w950630 G) :=
    w697631 (by push_cast [Nat.cast_sub w580543]; ring) (hdt _ _ w495959)
  have w006960 : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at w433292
    omega
  have w730101 : w476273 a (δ : ℕ) (C Δ) := by
    have h' := (w524708 ((0 : ℕ) : ℤ) Δ 1 w006960).2 w970347
    rw [mul_one, w433292] at h'
    exact w697631 (by simp) h'
  have w266954 : w476273 a ((p * δ + D : ℕ) : ℤ) R := by
    refine w858843 ?_ w898539.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have w838575 : w476273 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine w858843 ?_ w898539.2
    push_cast [Nat.cast_sub w053075]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, w058245⟩ := w110032
  have w928910 : w476273 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : w476273 a (δ : ℕ) (C Δ - b * derivative G) :=
      w334863 w730101 (w697631 (by rw [w588374]) (w933627 w369194 w469849))
    have h' := (w157548 N _ G _ hmonic w795580 hwG hnum).2
    rw [w058245, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub w692944]; ring) h'
  obtain ⟨h1, w420040⟩ := w188411.1
  have w130104 : w476273 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : w476273 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact w933627 (w630031 p w730101) hq
    have t2 : w476273 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      w858843 (by rw [← w392273]; push_cast; linarith) (w933627 (w933627 (w630031 p w369194) w133564) w205545)
    have h' := (w157548 N _ G _ hmonic w795580 hwG (w334863 (w334863 t1 t2) w266954)).2
    rw [w420040, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub (le_trans w073075 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, w004599⟩ := w188411.2
  have w499687 : w476273 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : w476273 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * w020806) := by
      rw [C_pow]
      exact w697631 (by congr 1; omega) (w933627 (w630031 p w730101) w883191)
    have t2 : w476273 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * w950630 G ^ p * qs) :=
      w697631 (by rw [← w896231]; push_cast; ring) (w933627 (w933627 (w630031 p w369194) (w630031 p w436790)) w205545)
    have h' := (w157548 N _ G _ hmonic w795580 hwG (w334863 (w334863 t1 t2) w838575)).2
    rw [w004599, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact w697631 (by push_cast [Nat.cast_sub w073075]; ring) h'
  have hCF : w288981 a (a * N) w517287 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [w365541.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact w365541.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [w365541.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have w337547 := hCF.v367928
  have w486996 : (v163401 w517287 (derivative w517287)).IsHomogeneous δ := by
    have h' := w594378 w365541 w337547.1 w337547.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [w129490, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (v545052 K (w324745 w517287)) =
        ξ (0, 0) ^ (a * N) * w640416 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (v545052 K (MvPolynomial.pderiv 1 (w324745 w517287))) =
        ξ (0, 0) ^ (a * N - a) *
          w640416 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (v545052 K (MvPolynomial.pderiv 2 (w324745 w517287))) =
        ξ (0, 0) ^ (a * N - 1) * w640416 (w950630 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (v545052 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * w640416 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative
          w517287)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [w508266 hCF ξ hx, hG]
    · rw [w636325, w508266 w337547 ξ hx, w873025, hG]
    · rw [w578474, w508266 hCF.w813908 ξ hx, w138310, hG]
    · rw [w638059 hL.w986610 ξ hx, hc]
    · rw [w705807 w486996 ξ hx, hΔ]
  have w537358 := hL.w147215
  rw [w973925, w112793] at w537358
  have w462166 := w403090 C0 (w000760 hCF)
  rw [← w537358] at w462166
  set w352017 := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K)
      (w324745 w486039)).coeff 1
  set w622371 := v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] (v163401 w517287 (derivative w517287)))
  set w492572 := v545052 K (w324745 w517287)
  set w189449 := v545052 K (MvPolynomial.pderiv 1 (w324745 w517287))
  set w623691 := v545052 K (MvPolynomial.pderiv 2 (w324745 w517287))
  set x0 : w292256 K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have w214820 : w622371 - w456546 a w779527 b * w189449 = w492572 * w456546 a (δ - a * N) hb1 := by
    refine w439190 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, w445233, -, -, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w640416 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w058245
    simp only [w964777, w165609, w435152] at w718637
    rw [map_sub, map_mul, map_mul, w534402, w445233, e0, w044560 w369194 ξ hx, w044560 w928910 ξ hx]
    set x := ξ (0, 0)
    have w456038 : x ^ w779527 * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, w588374]
    have w475049 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' w692944]
    linear_combination x ^ δ * w718637 - (w640416 b _ _ * w640416 (derivative G) _ _) * w456038 -
      (w640416 G _ _ * w640416 hb1 _ _) * w475049
  have hB1 : w622371 ^ p * w456546 a D q - x0 ^ p * w456546 a w779527 b ^ p * w456546 a (D - (a
      + 1) * p) qs *
      v545052 K C0 - w456546 a (p * δ + D) R = w492572 * w456546 a (p * δ + D - a * N) h1 :=
          by
    refine w439190 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, w164545, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w640416 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w420040
    simp only [w964777, w165609, w217427, w435152, Polynomial.eval_pow] at w718637
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [w534402, e0, w164545, w044560 hq ξ hx, w044560 w369194 ξ hx, w044560 w205545 ξ hx,
      w044560 w266954 ξ hx, w044560 w130104 ξ hx]
    set x := ξ (0, 0)
    have w456038 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have w475049 : x ^ p * (x ^ w779527) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← w392273]
      ring
    have w303567 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * w718637 + (Δ.eval _ ^ p * w640416 q _ _) * w456038 -
      (w640416 b _ _ ^ p * w640416 qs _ _ * w640416 c _ _) * w475049 - (w640416 G _ _ * w640416 h1 _ _) *
          w303567
  have w347809 : w622371 ^ p * w456546 a (D - 2 * p) w020806 - w456546 a w779527 b ^ p * w456546 a (D -
      (a + 1) * p) qs *
      w623691 ^ p - w456546 a (p * δ + D - 2 * p) R' = w492572 * w456546 a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine w439190 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, w337609, -, w534402⟩ := ev ξ hx
    have w718637 := congrArg (fun u => w640416 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) w004599
    simp only [w964777, w165609, w217427, w435152, Polynomial.eval_pow] at w718637
    simp only [map_sub, map_mul, map_pow]
    rw [w534402, e0, w337609, w044560 w883191 ξ hx, w044560 w369194 ξ hx, w044560 w205545 ξ hx,
      w044560 w838575 ξ hx, w044560 w499687 ξ hx]
    set x := ξ (0, 0)
    have w456038 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have w475049 : (x ^ w779527) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← w896231]
      ring
    have w303567 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * w718637 + (Δ.eval _ ^ p * w640416 w020806 _ _) * w456038 -
      (w640416 b _ _ ^ p * w640416 qs _ _ * w640416 (w950630 G) _ _ ^ p) * w475049 - (w640416 G _ _ *
          w640416 h2 _ _) * w303567
  have w561437 : w622371 ^ p = w456546 a w779527 b ^ p * w189449 ^ p + w492572 ^ p * w456546 a (δ - a * N) hb1 ^
      p := by
    rw [show w622371 = w456546 a w779527 b * w189449 + w492572 * w456546 a (δ - a * N) hb1
        by linear_combination w214820,
      add_pow_char, mul_pow, mul_pow]
  have key : w622371 ^ p * (w456546 a D q + w456546 a (D - (a + 1) * p) qs * w730362 p a +
        w456546 a (D - 2 * p) w020806 * w916587 p) =
      w456546 a (p * δ + D) R + w456546 a (p * δ + D - 2 * p) R' * w916587 p +
        w492572 * (w456546 a (p * δ + D - a * N) h1 + w456546 a (p * δ + D - 2 * p - a * N) h2
            * w916587 p) +
        w492572 ^ p * (w456546 a (δ - a * N) hb1 ^ p * w456546 a (D - (a + 1) * p) qs *
            w730362 p a -
          ((a * N : ℕ) : w292256 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            w456546 a w779527 b ^ p * w456546 a (D - (a + 1) * p) qs) +
        w352017 * (x0 ^ p * w456546 a w779527 b ^ p * w456546 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + w916587 p * w347809 + (w456546 a (D - (a + 1) * p) qs * w730362 p
        a) * w561437 -
      (w456546 a w779527 b ^ p * w456546 a (D - (a + 1) * p) qs) * w462166
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : w292256 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (w804696 a
        p) m →
        φ.IsWeightedHomogeneous (w804696 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : w292256 K) ^ n).IsWeightedHomogeneous (w804696 a p) (n *
            w804696 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (w804696 a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : w292256 K).IsWeightedHomogeneous (w804696 a p)
            (w804696 a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (w804696 a p)
    have w775492 : (MvPolynomial.C (a : K) : w292256 K) = (a : w292256 K) := map_natCast _ _
    have hS1 : (w730362 p a : w292256 K).IsWeightedHomogeneous (w804696 a p) (p + p *
        a) := by
      rw [w730362, ← w775492]
      exact (wt (by simp [w804696, w814969]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [w804696, w814969]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (w804696 a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have w857782 : (w916587 p : w292256 K).IsWeightedHomogeneous (w804696 a p) (2 * p) :=
        by
      rw [w916587]
      exact (wt
          (by simp [w804696, w814969]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [w804696, w814969]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((w811418 p w205545).mul hS1)
    have w694113 := wt (n := D) (by omega) ((w811418 p w883191).mul w857782)
    exact ((w811418 p hq).add e2).add w694113
  ·
    obtain ⟨A1, hA1⟩ := w339813 w898539.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := w339813 w898539.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub w053075]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), w492572, w352017} := Ideal.subset_span (by simp)
    have w378190 : w492572 ∈ Ideal.span {x0 ^ (D + k), w492572, w352017} := Ideal.subset_span (by simp)
    have w731130 : w352017 ∈ Ideal.span {x0 ^ (D + k), w492572, w352017} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ w378190))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ w378190 p hp1))) (Ideal.mul_mem_right _ _ w731130)
  ·
    intro ξ w269230 w546144 hx _ w181890 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, w269230, w546144, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [w044560 w266954 ξ hx, w044560 w838575 ξ hx] at hk'
    apply w181890
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have w824431 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [w824431] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * w640416 R t0 s0 + w640416 R' t0 s0 * MvPolynomial.eval ξ (w916587 p)) =
            0 := by
      linear_combination -hk'
    have w911673 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination w911673

end w403962.w897473
