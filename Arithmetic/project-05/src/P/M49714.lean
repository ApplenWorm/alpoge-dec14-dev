module
public import P.M70210
public import P.M11848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

private theorem w073461 {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : w667447 r → ℝ} (ho : 0 ≤ o)
    (w638113 : o ≤ h) (hA : 0 ≤ A) (w665042 : A ≤ q * h + o) (w513829 : 10 * (q + 2) * h ≤ J) (w632629 : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (w264725 : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ w667447.w136368 ≤ h + o) (hb : ℓ w667447.v198511 ≤ h + o)
    (hβ : ℓ w667447.beta ≤ (q * h - A + o) / r) (hc : ℓ w667447.v537254 ≤ A + o) (x : w667447 r) :
    ℓ x ≤ w726179 q r h o A J (fun y => ℓ y / J) x * J ∧ w726179 q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ w726179 q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans w638113
  have w348626 : 0 ≤ q * h := mul_nonneg hq hh
  unfold w726179
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ w632629.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ w632629]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') w632629.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ w632629.ne']
      exact hc
    · rw [div_le_iff₀ w632629]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ w632629.ne'], ?_, div_nonneg (hℓ x) w632629.le⟩
    rw [div_le_iff₀ w632629]
    linarith [w264725 x]

theorem w834466 : w171228 := by
  intro w932139 w468367 w045178 w542852 w911481 w377841 w806440 w601432 cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ w995398 G hG hsq B hB a b
    hb hy w671926
  by_contra hcon
  obtain ⟨hgk, -, w810295, -, -, w795580, w367731, hl, -⟩ := w045178 s m κ d q t hd hq
  have hB0 : 0 ≤ B := (w779849 _).trans (hB 0)
  have hL := w421693 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ w160667 s m κ d q t := by exact_mod_cast w810295
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (w265872 q t) * (w627752 F + B) := ⟨_, rfl⟩
  have w116903 : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ w701306 q s (w246861 s q t) m * o := mul_nonneg (Nat.cast_nonneg _) w116903
  have w307765 : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) w116903
  have w579870 : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) w116903
  have w125360 : (3 * w701306 q s (w246861 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      w351061.ht ((a : F) / b) := by
    have e : (v088870 cF s m d q t J₀ Q : ℝ) * (w627752 F + B) =
        (3 * w701306 q s (w246861 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (w627752 F + B) := by
      rw [ho, v088870]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ w627752 F + B)
    linarith
  have w928854 : (Q : ℝ) * w627752 F ≤ w351061.ht ((a : F) / b) := by
    have e : (v088870 cF s m d q t J₀ Q : ℝ) * (w627752 F + B) =
        (3 * w701306 q s (w246861 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (w627752 F + B) := by
      rw [ho, v088870]
      push_cast
      ring
    have h1 : (Q : ℝ) * w627752 F ≤ Q * (w627752 F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (w627752 F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * w701306 q s (w246861 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) w116903
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (w265872 q t) (w182598 q m) w995398 hq w367731 G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have w638113 := fd.small.2
  have w420040 : 1 ≤ h := by linarith
  have w724898 : (3 * w701306 q s (w246861 s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have w376869 : 8 * d * o ≤ h := by linarith
  have w070215 : Q * (2 * o) ≤ h := by linarith
  have hN : w708932 q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (w182598 q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have w757178 : w618599 d q m h = 10 * d * P * h := by rw [hP, w618599]
  have w767044 : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ w182598 q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have w627885 : 0 ≤ P * h := mul_nonneg (by linarith) w767044
  have hdP : 10 * P * h ≤ w618599 d q m h := by
    rw [w757178]
    linarith [mul_nonneg (sub_nonneg.2 hd') w627885]
  have w954294 : 6 * d * h ≤ w618599 d q m h := by
    rw [w757178]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) w767044
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have w632629 : 0 < w618599 d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have w264725 : ∀ x, w168457 (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have w968726 : ∀ x, v023688 (Algebra.norm ℤ (z x)) ≤ d * w168457 (z x) := fun x => by
    have := w047811 (z x)
    rwa [w995398] at this
  have w768266 : 10 * ((q : ℝ) + 2) * h ≤ w618599 d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 w767044]
  have hwt := w073461 (q := q) (J := w618599 d q m h) (ℓ := fun x => w168457 (z x)) (by omega) w116903 w638113
    fd.mean.1 fd.mean.2 w768266 w632629 (fun x => w779849 _) (fun x => by linarith [w264725 x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have w629084 : h ≤ d * h := le_mul_of_one_le_left w767044 hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : w667447 (w265872 q t) → ℝ, τ = w726179 q (w265872 q t) h o A (w618599 d q m h)
      (fun y => w168457 (z y) / w618599 d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have w258043 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * w618599 d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have w720615 : ∀ x, v023688 (Algebra.norm ℤ (z x)) ≤ w618599 d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (w264725 x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := w968726 x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) w627885
    rw [w757178]
    linarith
  have hrel : ∀ i, (v748800 (𝓞 F) (w265872 q t) (w182598 q m) G' s₀ n₀ M i).totalDegree ≤
        w160667 s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((v748800 (𝓞 F) (w265872 q t) (w182598 q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          w618599 d q m h) ∧
      eval z (v748800 (𝓞 F) (w265872 q t) (w182598 q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(w542852 (𝓞 F) q (w265872 q t) (w182598 q m) G' s₀ n₀ M w367731 fd.w475112 i).trans w795580, fun c => by
      have h1 := w911481 F (w265872 q t) (w182598 q m) G' s₀ n₀ M o w367731 w116903 fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * w168457 _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, w318563 d q s (w246861 s q t) m κ j ≤ w160667 s m κ d q t ∧
      v023688 (Algebra.norm ℤ (z (v485645 (w265872 q t) j))) ≤ w618599 d q m h / 5 ∧
      0 ≤ w911179 d q (w265872 q t) s (w246861 s q t) m κ τ j ∧
      w911179 d q (w265872 q t) s (w246861 s q t) m κ τ j + 1 / (w160667 s m κ d q t : ℝ) ≤
        w318563 d q s (w246861 s q t) m κ j *
          (v023688 (Algebra.norm ℤ (z (v485645 (w265872 q t) j))) / w618599 d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), w720615 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨w586492, g1⟩ := w932139 d q t s m κ h o A (w708932 q G a b) (fun y => w168457 (z y) / w618599 d q m h)
        hd hq (by linarith) w116903 w724898 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at w586492 g1
      exact ⟨w586492, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead w632629.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨w586492, g1⟩ := w468367 d q t s m κ h o A (fun y => w168457 (z y) / w618599 d q m h) hd hq (by linarith) w116903 w376869
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at w586492 g1
      exact ⟨w586492, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a w632629.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, w333658⟩ := fd.ne
  have w406952 : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z w667447.w136368) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 w333658)
  have w840199 : v023688 (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z w667447.w136368)) ≤
      w160667 s m κ d q t * w618599 d q m h := by
    have e1 := w291279 (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z w667447.w136368))
    have e2 := w291279 (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have w694113 := w291279 (s₀ * n₀) M
    have w033666 := w291279 s₀ n₀
    obtain ⟨c1, c2, w915672, w905775⟩ := fd.const
    have w199058 : (1 : ℝ) ≤ w265872 q t := by exact_mod_cast (by omega : 1 ≤ w265872 q t)
    have w306810 : v023688 s₀ ≤ w265872 q t * v023688 s₀ := le_mul_of_one_le_left (w796135 _) w199058
    have w004264 : v023688 (Algebra.norm ℤ Δ) ≤ d * w168457 Δ := by
      have := w047811 Δ
      rwa [w995398] at this
    have w533831 : d * w168457 Δ ≤ d * o := mul_le_mul_of_nonneg_left w905775 (by linarith)
    have w383179 : d * w168457 (z w667447.w136368) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have w227239 : d * o ≤ d * h := mul_le_mul_of_nonneg_left w638113 (by linarith)
    have w492424 : w618599 d q m h ≤ w160667 s m κ d q t * w618599 d q m h :=
      le_mul_of_one_le_left w632629.le (by linarith)
    linarith [w968726 w667447.w136368]
  obtain ⟨p, hp, σ, w729626, hkp, hσ, w225853⟩ := hO F w995398 (w618599 d q m h) z
    (v748800 (𝓞 F) (w265872 q t) (w182598 q m) G' s₀ n₀ M) (v485645 (w265872 q t))
    (w318563 d q s (w246861 s q t) m κ) τ (w911179 d q (w265872 q t) s (w246861 s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * w627752 F ≤ _; linarith) w258043 hrel hst w406952 w840199
  obtain ⟨w965044, u, w, w086869, w358853⟩ := fd.w739387
  obtain ⟨w859874, w365541, hconst⟩ := w806440 hR F p d q σ hσ G' s₀ n₀ M Δ w965044 u w (by omega) fd.w475112 w086869 w358853
    (fun hdvd => w729626 (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (w246861 s q t) m κ d (w265872 q t) (w160667 s m κ d q t) hc hd hq w367731 hl le_rfl p
    hkp w859874 τ (fun x => (hwt x).2.2)
  have w586463 := w377841 F p (w080701.w702044 p) d q (w265872 q t) m (w182598 q m) σ G' s₀ n₀ M w859874 w365541 hconst
  rw [w839517, ← w586463] at he
  exact w601432 F p d (w265872 q t) m σ z e hσ (fun hdvd => w729626 (hdvd.mul_left _)) (w225853 _ he)

end w439130.w000119
