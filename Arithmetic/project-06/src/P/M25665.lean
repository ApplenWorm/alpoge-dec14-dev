import P.M94622

noncomputable section
namespace w439130.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem w612701 (u : K[X][X]) (i : ℕ) : (w277076 u).coeff i = derivative (u.coeff i) := by
  unfold w277076
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem w847251 (u v : K[X][X]) : w277076 (u + v) = w277076 u + w277076 v := by
  ext1 i; simp only [w612701, coeff_add, derivative_add]

private theorem w680196 (u v : K[X][X]) : w277076 (u * v) = w277076 u * v + u * w277076 v := by
  ext1 i
  simp only [w612701, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem w407716 (c : K) : w277076 (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [w612701, coeff_C, coeff_zero]; split_ifs <;> simp

theorem w341926 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (w277076 u).map (mapRingHom f) = w277076 (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, w612701, coe_mapRingHom, derivative_map]

private theorem w813109 (G u v : K[X][X]) : w443779 G (u * v) = w443779 G u * v + u * w443779 G v := by
  simp only [w443779, w680196, derivative_mul]; ring

theorem w159844 (G u : K[X][X]) (c : K) : w443779 G (C (C c) * u) = C (C c) * w443779 G u := by
  rw [w813109]; simp only [w443779, w407716, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem w447699 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (w443779 G u).map (mapRingHom f) = w443779 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [w443779, Polynomial.map_sub, Polynomial.map_mul, w341926, derivative_map]

theorem w665936 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : w063382 G u w) :
    w063382 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold w063382 at h ⊢
  rw [derivative_map, ← w447699, ← w447699, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem w558428 (G₁ G₂ : K[X][X]) :
    w063382 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * w277076 G₁ - w277076 G₂ * derivative G₁))) +
        derivative G₂ * w443779 (G₁ * G₂) (derivative G₁) - derivative G₁ * w443779 (G₁ * G₂) (derivative G₂)) := by
  unfold w063382
  simp only [w443779, w680196, w847251, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem w759515.mono {A A' T T' : ℕ} {u : K[X][X]} (h : w759515 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    w759515 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem w759515.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : w759515 A₁ T₁ u) (w573381 : w759515 A₂ T₂ v) :
    w759515 (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 w573381.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (w573381.2 _))⟩

private theorem w759515.add {A T : ℕ} {u v : K[X][X]} (hu : w759515 A T u) (w573381 : w759515 A T v) : w759515 A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 w573381.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (w573381.2 i))⟩

private theorem w759515.v480196 {A T : ℕ} {u : K[X][X]} (hu : w759515 A T u) : w759515 A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem w759515.v121055 {A T : ℕ} {u v : K[X][X]} (hu : w759515 A T u) (w573381 : w759515 A T v) : w759515 A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add w573381.v480196

theorem w759515.w599321 {A T : ℕ} {u : K[X][X]} (c : K) (hu : w759515 A T u) : w759515 A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem w759515.v367928 {A T : ℕ} {u : K[X][X]} (hu : w759515 A T u) : w759515 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem w759515.w277076 {A T : ℕ} {u : K[X][X]} (hu : w759515 A T u) : w759515 A T (w277076 u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [w612701, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [w612701]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem w344343 {a A n : ℕ} {u : K[X][X]} (hw : w654877 a (n : ℕ) u) (hA : u.natDegree ≤ A) : w759515 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem w945389 {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem w133196 : w827997 := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 w578897 w053627 hN w291740 hwt
  have w795580 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨w247127, w187560⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have w747348 : w759515 G₁.natDegree (a * G₁.natDegree) G₁ := w344343 w247127 le_rfl
  have w583709 : w759515 G₂.natDegree (a * G₂.natDegree) G₂ := w344343 w187560 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, w795580]
  have hg : derivative G ≠ 0 :=
    w945389 (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) w291740)
  refine ⟨hg, ?_⟩
  have w469865 : derivative G₂ ≠ 0 := w945389 h2 w053627 (hcast _ w053627 (by omega))
  have bG : w759515 N (a * N) G := by rw [hG, ← w795580, mul_add]; exact w747348.mul w583709
  have w774495 := bG.v367928
  have w886638 := bG.w277076
  have w222038 := w747348.v367928
  have w265926 := w583709.v367928
  have bu : w759515 (N - 1) (a * N) (derivative G₁ * G₂) := (w222038.mul w583709).mono (by omega) (by omega)
  have w956954 : w759515 N (a * N) (derivative G₂ * w277076 G₁ - w277076 G₂ * derivative G₁) :=
    ((w265926.mul w747348.w277076).mono (by omega) (by omega)).v121055 ((w583709.w277076.mul w222038).mono (by omega) (by omega))
  have w881977 : w759515 (N + G₁.natDegree) (a * N + a * G₁.natDegree) (w443779 G (derivative G₁)) :=
    ((w774495.mul w222038.w277076).mono (by omega) (by omega)).v121055 ((w886638.mul w222038.v367928).mono (by omega) (by omega))
  have w716501 : w759515 (N + G₂.natDegree) (a * N + a * G₂.natDegree) (w443779 G (derivative G₂)) :=
    ((w774495.mul w265926.w277076).mono (by omega) (by omega)).v121055 ((w886638.mul w265926.v367928).mono (by omega) (by omega))
  have w030874 : 2 * a * N = a * N + a * N := by ring
  have t1 : w759515 (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * w277076 G₁ - w277076 G₂ * derivative G₁)) := ((w222038.mul w265926).mul w956954).mono (by omega) (by omega)
  have t2 : w759515 (2 * N) (2 * a * N) (derivative G₂ * w443779 G (derivative G₁)) :=
    (w265926.mul w881977).mono (by omega) (by omega)
  have w823203 : w759515 (2 * N) (2 * a * N) (derivative G₁ * w443779 G (derivative G₂)) :=
    (w222038.mul w716501).mono (by omega) (by omega)
  have w202979 : w759515 (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * w277076 G₁ - w277076 G₂ * derivative G₁))) + derivative G₂ * w443779 G (derivative G₁) -
        derivative G₁ * w443779 G (derivative G₂)) := by
    have w368369 := t1.add t1
    rw [← two_mul] at w368369
    exact (w368369.v480196.add t2).v121055 w823203
  have hR := w558428 G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, w265926.v480196.mono (by omega) (by omega),
      (w583709.w599321 _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr w469865)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, w202979, hR, Or.inr hex⟩

end CharP

section CharZero

theorem w198499 : w915029 := by
  intro hk L _ _ N G w295639 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := w295639.map _
  have w285842 : (G.map (mapRingHom ι)).natDegree = N := by rw [w295639.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    w945389 hmb (by omega) (by rw [w285842]; exact_mod_cast (by omega : N ≠ 0))
  have w375690 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [w285842])
  constructor
  · intro u w hu hR
    have hRb := w665936 ι hR
    obtain ⟨w246440, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have w579418 : u.map (mapRingHom ι) - C (C w246440) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [w285842]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans w375690))) (by omega)
    have w977443 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, w295639.coeff_natDegree, one_mul]
    have w734129 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp w579418)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, w977443, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at w734129
    have w595136 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have w787745 : w246440 = ι c := by
      rw [map_div₀, w734129, map_natCast]
      exact (mul_div_cancel_right₀ w246440 (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← w787745, ← derivative_map]
      exact sub_eq_zero.mp w579418
    refine ⟨?_, c, hu'⟩
    unfold w063382 at hR
    rw [hu', w159844] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left w295639.ne_zero
  · intro x y hy hxy
    have w363174 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination w363174⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [w285842]; exact lt_of_le_of_lt natDegree_map_le hy)
      have w049452 : y = 0 := hinj (by simpa using hy0)
      rw [w049452, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right w295639.ne_zero, w049452⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end w439130.D
