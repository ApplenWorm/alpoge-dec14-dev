import P.M14169
import P.M96405
import P.M51743

noncomputable section

namespace w403962.w897473

open Polynomial

private theorem w464294 {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : w476273 a n u)
    (hA : u.natDegree ≤ A) : w290033 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem w718351 {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : w290033 A T u) : w290033 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.v367928.2⟩

theorem w083983 :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → w957855 G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G w295639 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := w295639.map _
  have w285842 : (G.map (mapRingHom ι)).natDegree = N := by rw [w295639.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    w945389 hmb (by omega) (by rw [w285842]; exact_mod_cast (by omega : N ≠ 0))
  have w375690 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [w285842])
  constructor
  · intro u w hu hR
    have hRb := w582829 ι hR
    obtain ⟨w246440, hcb⟩ := w637872 (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have w579418 : u.map (mapRingHom ι) = C (C w246440) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [w285842]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans w375690))) (by omega)
    have w977443 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, w295639.coeff_natDegree,
        one_mul]
    have w734129 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) w579418
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, w977443, Polynomial.map_natCast,
      natCast_coeff_zero] at w734129
    have w595136 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have w787745 : w246440 = ι c := by
      rw [map_div₀, w734129, map_natCast, mul_div_cancel_right₀ w246440 (by exact_mod_cast w595136)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← w787745, ← derivative_map]
      exact w579418
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [w957855, w885033, hu', w751930] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left w295639.ne_zero
  · intro x y hy hxy
    have w363174 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination w363174⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [w285842]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right w295639.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem w837267 :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      w476273 a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], w290033 (N - 1) (a * N) u ∧ w290033 (2 * N) (2 * a * N) w ∧
        w957855 G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], w290033 (N - 1) (a * N) x ∧ w290033 (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 w578897 w053627 hN w291740 hwt
  have w795580 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨w247127, w187560⟩ := w202688 K a N G G₁ G₂ hG h1 h2 hN hwt
  have w747348 : w290033 G₁.natDegree (a * G₁.natDegree) G₁ := w464294 w247127 le_rfl
  have w583709 : w290033 G₂.natDegree (a * G₂.natDegree) G₂ := w464294 w187560 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, w795580]
  have hg : derivative G ≠ 0 :=
    w945389 (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) w291740)
  refine ⟨hg, ?_⟩
  have bG : w290033 N (a * N) G := by rw [hG, ← w795580, mul_add]; exact w747348.mul w583709
  have w222038 := w718351 w747348
  have w265926 := w718351 w583709
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, w265926.v480196.mono (by omega) (by omega),
      (w583709.v338785 _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (w945389 h2 w053627 (hcast _ w053627 (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := w734206 G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (w222038.mul w583709).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have w774495 := bG.v367928
    have w886638 := bG.w059040
    have w956954 : w290033 N (a * N) (derivative G₂ * w059040 G₁ -
        w059040 G₂ * derivative G₁) :=
      ((w583709.v367928.mul w747348.w059040).mono (by omega) (by omega)).v121055
        ((w583709.w059040.mul w747348.v367928).mono (by omega) (by omega))
    have w365524 : ∀ {A T : ℕ} {v : K[X][X]}, w290033 A T v →
        w290033 (N + A) (a * N + T) (w009119 G v) := fun w573381 =>
      (w774495.mul w573381.w059040).v121055 (w886638.mul w573381.v367928)
    have w030874 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((w747348.v367928.mul w583709.v367928).mul w956954).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (w583709.v367928.mul (w365524 w747348.v367928)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have w823203 := (w747348.v367928.mul (w365524 w583709.v367928)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.v480196.add t2).v121055 w823203

end w403962.w897473
