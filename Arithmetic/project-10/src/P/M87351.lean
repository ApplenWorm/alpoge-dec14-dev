module
public import P.M20256

namespace w387988

open w351061 PowerSeries WeierstrassCurve

private lemma w363669 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : w455211 W P) :
    w455211 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1,
      map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
      map_zero]
  · have h := congrArg (PowerSeries.map f) h3
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    simpa using h

private lemma w386913 (hU : w068282) (hT : w270309)
    (W : WeierstrassCurve ℤ) {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) :
    ∃ P ψ, P.1 = t ∧ w551079 W P ψ := by
  obtain ⟨w, hw, -⟩ := hU ℤ W t ht
  obtain ⟨ψ, hψ, -⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).1 _ (w363669 _ hw)
  exact ⟨(t, w), ψ, rfl, hw, hψ⟩

private lemma w084406 (hT : w270309) {W : WeierstrassCurve ℤ}
    {P Q : ℤ⟦X⟧ × ℤ⟦X⟧} {φ ψ : ℚ⟦X⟧} (hP : w551079 W P φ) (hQ : w551079 W Q ψ)
    {n : ℕ} (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    (∀ j < n, coeff j φ = coeff j ψ) ∧
      ((coeff n P.1 - coeff n Q.1 : ℤ) : ℚ) = coeff n φ - coeff n ψ := by
  have h' : ∀ j < n, coeff j (P.1.map (Int.castRingHom ℚ)) =
      coeff j (Q.1.map (Int.castRingHom ℚ)) := by
    intro j hj
    rw [coeff_map, coeff_map, h j hj]
  obtain ⟨h1, h2⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).2 _ _ φ ψ
    (w363669 _ hP.1) (w363669 _ hQ.1) hP.2 hQ.2 n
  refine ⟨h1.1 h', ?_⟩
  rw [← h2 h', coeff_map, coeff_map]
  push_cast
  rfl

private noncomputable def w139714 (W : WeierstrassCurve ℤ) (χ : ℚ⟦X⟧) (p n : ℕ) : ℚ :=
  (p * coeff n χ - (if p ∣ n then w083312 W p * coeff (n / p) χ else 0) +
    (if p ^ 2 ∣ n then w264385 W p * coeff (n / p ^ 2) χ else 0)) / p

private lemma w892969 {W : WeierstrassCurve ℤ} {φ ψ : ℚ⟦X⟧} (hφ : w687022 W φ)
    (hψ : w687022 W ψ) (w018247 : constantCoeff φ = 0) (w774950 : constantCoeff ψ = 0) {n : ℕ}
    (h : ∀ j < n, coeff j φ = coeff j ψ) : ∃ c : ℤ, coeff n φ - coeff n ψ = c := by
  have w740289 : ∀ k : ℕ, 1 < k → coeff (n / k) φ = coeff (n / k) ψ := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        w018247, w774950]
    · exact h _ (Nat.div_lt_self hn hk)
  have hden : ∀ p : ℕ, p.Prime → ¬ p ∣ (coeff n φ - coeff n ψ).den := by
    intro p hp hpd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : w139714 W φ p n - w139714 W ψ p n = coeff n φ - coeff n ψ := by
      unfold w139714
      rw [w740289 p hp.one_lt, w740289 (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)]
      field_simp
      ring
    have hdvd := Rat.sub_den_dvd (w139714 W φ p n) (w139714 W ψ p n)
    rw [e] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h1 | h1
    · exact hφ p n hp h1
    · exact hψ p n hp h1
  have w110546 : (coeff n φ - coeff n ψ).den = 1 := by
    by_contra w713276
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd w713276
    exact hden p hp hpd
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one w110546).symm⟩

private def w346110 (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) (n : ℕ) (t : ℤ⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ ∃ P ψ, P.1 = t ∧ w551079 W P ψ ∧ ∀ j < n, coeff j ψ = coeff j φ

private lemma w056366 (hU : w068282) (hT : w270309)
    (hL : w735039) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (w018247 : constantCoeff φ = 0)
    (hφ : w687022 W φ) {n : ℕ} {t : ℤ⟦X⟧} (ht : w346110 W φ n t) :
    ∃ t', w346110 W φ (n + 1) t' ∧ ∀ j < n, coeff j t' = coeff j t := by
  obtain ⟨w846707, P, ψ, rfl, hP, w763468⟩ := ht
  obtain ⟨c, hc⟩ :=
    w892969 hφ (hL W P ψ hP) w018247 hP.2.1 (fun j hj => (w763468 j hj).symm)
  have hcoeff : ∀ j, coeff j (P.1 + C c * X ^ n) = coeff j P.1 + if j = n then c else 0 := by
    intro j
    rw [map_add, coeff_C_mul_X_pow]
  have w758230 : constantCoeff (P.1 + C c * X ^ n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, coeff_zero_eq_constantCoeff_apply, w846707]
    split_ifs with h0
    · subst h0
      have hc0 : (c : ℚ) = 0 := by
        rw [← hc, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, w018247,
          hP.2.1, sub_zero]
      rw [zero_add]
      exact_mod_cast hc0
    · rfl
  obtain ⟨Q, χ, w146387, hQ⟩ := w386913 hU hT W w758230
  have w800715 : ∀ j < n, coeff j Q.1 = coeff j P.1 := by
    intro j hj
    rw [w146387, hcoeff, ite_eq_right hj.ne, add_zero]
  obtain ⟨h1, h2⟩ := w084406 hT hQ hP w800715
  refine ⟨_, ⟨w758230, Q, χ, w146387, hQ, ?_⟩, fun j hj => by rw [hcoeff, ite_eq_right hj.ne, add_zero]⟩
  intro j hj
  rcases Nat.lt_add_one_iff_lt_or_eq.1 hj with hj | rfl
  · rw [h1 j hj, w763468 j hj]
  · rw [w146387, hcoeff, ite_eq_left rfl] at h2
    push_cast at h2
    linarith

private lemma w462592 (hU : w068282) (hT : w270309)
    (hL : w735039) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (w018247 : constantCoeff φ = 0)
    (hφ : w687022 W φ) : ∃ s : ℕ → ℤ⟦X⟧, (∀ n, w346110 W φ n (s n)) ∧
      ∀ n, ∀ j < n, coeff j (s (n + 1)) = coeff j (s n) := by
  have base : w346110 W φ 0 0 := by
    obtain ⟨P, ψ, hP1, hP⟩ := w386913 hU hT W (t := 0) (map_zero _)
    exact ⟨map_zero _, P, ψ, hP1, hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  choose! g hg hg' using fun n (t : ℤ⟦X⟧) (ht : w346110 W φ n t) =>
    w056366 hU hT hL w018247 hφ ht
  have hs : ∀ n, w346110 W φ n (Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hg n _ ih
  exact ⟨fun n => Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n, hs, fun n => hg' n _ (hs n)⟩

public theorem w287963 : w704300 := by
  intro hU hT hL W φ w018247 hφ
  obtain ⟨s, hs, hss⟩ := w462592 hU hT hL w018247 hφ
  have hstab : ∀ j m, j < m → coeff j (s m) = coeff j (s (j + 1)) := by
    intro j m hm
    induction m with
    | zero => exact absurd hm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hm with h | h
      · rw [hss m j h, ih h]
      · rw [h]
  have w404670 : constantCoeff (PowerSeries.mk fun j => coeff j (s (j + 1))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact (hs 1).1
  obtain ⟨P, ψ, hP1, hP⟩ := w386913 hU hT W w404670
  have hψ : ψ = φ := by
    ext n
    obtain ⟨-, Q, χ, w146387, hQ, w763468⟩ := hs (n + 1)
    have w800715 : ∀ j < n + 1, coeff j P.1 = coeff j Q.1 := by
      intro j hj
      rw [hP1, w146387, coeff_mk, hstab j (n + 1) hj]
    rw [(w084406 hT hP hQ w800715).1 n (Nat.lt_add_one n), w763468 n (Nat.lt_add_one n)]
  exact ⟨P, hψ ▸ hP⟩

end w387988
