import Mathlib
import P.M31259
import P.M90011
import P.M39309
import P.M69380
import P.M61209
import P.M27417
import P.M87864
import P.M03811
import P.M87380

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w688363

open WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

def v574918 (τ : ℂ) (hτ : τ ∈ v017302) : PeriodPair :=
  w733392.w556726.w379089.w951001 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem w897719 (τ : ℂ) (hτ : τ ∈ v017302) (z : ℂ) :
    z ∈ (v574918 τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem w916866 (τ : ℂ) (hτ : τ ∈ v017302) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have w588651 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at w588651
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp w588651 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem w823111 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem w956148 (l : ℂ) (L : PeriodPair) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (a b : ℂ)
    (e : w474454 L l a = w474454 L l b) : a - b ∈ L.lattice := by
  obtain ⟨w081924, w441061, -⟩ := w343570 l L h
  rw [← w441061]
  have := w081924 (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem w073341 {l m : ℂ} (h : m = l) (P : (w733392.w651222 m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) h) P := by
  subst h
  rfl

theorem w677433 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (w733392.w651222 l).toAffine.Point)
    (k : ℤ) : w199170 σ l h (k • P) = k • w199170 σ l h P := by
  unfold w199170
  rw [map_zsmul]
  exact w073341 h _ k

theorem w444814 (τ : ℂ) (hτ : τ ∈ v017302) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have w795422 := congrArg Complex.re hq
  have w588651 := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at w795422 w588651
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination w588651
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at w795422
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination w795422
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem w852065 (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have w734129 : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (w734129.dvd_of_dvd_mul_left hb')
    (w734129.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ v017302) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem w933310 (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (w364974 (v574918 τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [w880578, w897719] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := w916866 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem v199436 (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (w364974 (v574918 τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (w364974 (v574918 τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (w364974 (v574918 τ hτ) s hs).lattice := by
  rw [w880578, w897719] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨w066881, w570428, w818222⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * w066881 + n * c : ℤ) : ℂ) + ((a * w570428 - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * w818222 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := w916866 τ hτ _ _ e
  have hd : a ∣ n := w852065 a n b c ha.ne' hp ⟨m - w570428, by linarith⟩ ⟨-w066881, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [w880578, w897719]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have w824370 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * w824370

end Core

theorem w773615 (L M M'' : PeriodPair) (u w991243 : ℂ) (hM : w498123 L M u) (w384687 : w498123 L M'' w991243)
    (w450000 x0 : ℤ) (h1 : w991243 - (w450000 : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * w991243 ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [w384687 z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * w450000, ?_⟩
    have e : z - ((k * w450000 : ℤ) : ℂ) * u = (z - (k : ℂ) * w991243) + (k : ℂ) * (w991243 - (w450000 : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (w823111 L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * w991243 = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * w991243) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (w823111 L k h2)

theorem w569499 (L : PeriodPair) (u w991243 : ℂ) (a w450000 : ℤ) (ha : 0 < a)
    (w532320 : w991243 - (w450000 : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * w991243 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (w472461 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * w991243 ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right w450000 ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have w916769 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * w991243 ∈ L.lattice := by
    have e : (a' : ℂ) * w991243 = (a' : ℂ) * (w991243 - (w450000 : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (w823111 L a' w532320) (w823111 L k' hau)
  have hd := w472461 a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left w916769).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * w991243 = (-(x : ℂ)) * (w991243 - (w450000 : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * w450000 + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := w823111 L (-x) w532320
  push_cast at this
  exact add_mem this (w823111 L y hau)

end

end w099071.G.w688363

namespace w099071.G.w688363

open WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

theorem w554639 : w804690 := by
  intro F hF τ a b c hτ ha hp hq w123259
  obtain ⟨l, w308160, w239942, hjl, w459039, w414234, w011314, w203289, w717103⟩ := w300893 F hF (w478872 τ) w123259
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have w367731 : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have w271343 : r ^ 2 ∈ w459039 := by
    rw [w367731]
    exact intCast_mem w459039 _
  obtain ⟨w367924, w894355, w496097, w392273, w413458⟩ := w662084 w459039 w203289 r w271343
  have w940700 : (a : ℂ) * τ ∈ w367924 := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem w496097 (intCast_mem w367924 b)) (inv_mem (intCast_mem w367924 2))
  have w639384 : l ∈ w367924 := w894355 w011314
  obtain ⟨w763331, -, w368182⟩ := w733392.w556726.w708189 l w308160 w239942
  obtain ⟨hJ1, hJ2, w846345⟩ := w099071.J.w838357.2.1
  have w201861 : w099071.P.w289135 (v574918 τ hτ) = w099071.P.w289135 w763331 := by
    rw [hJ2 w763331 l w368182, hjl, hJ1 (v574918 τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show w478872 (τ / 1) = w478872 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := w846345 _ _ w201861
  set L := w364974 (v574918 τ hτ) s hs with hL
  have w878169 : L.lattice = w763331.lattice := by
    ext z
    rw [w880578]
    constructor
    · intro h
      have : z ∈ (w763331.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (w763331.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (v574918 τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have w117693 : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l := by
    obtain ⟨e2, w694113⟩ := w147027 L w763331 w878169
    unfold w733392.w556726.w069397
    rw [e2, w694113]
    exact w368182
  set β : ℂ := (a : ℂ) * τ with hβ
  have w551961 : 0 < τ.im := hτ
  have w893207 : β ∈ v017302 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) w551961
  have w814361 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt w893207)
  have hc := w444814 τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have w220496 : w099071.J.v785893 g := by
    intro d hd
    have w254759 := hd 0 1
    have w754179 := hd 1 0
    have w206190 := hd 1 1
    simp [hg] at w254759 w754179 w206190
    exact hp d w254759 w206190 w754179
  have w837512 : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := w169157 L β g w220496 w837512 hb1 hb2
  have w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have w557776 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := w495384 w186251 w367924 l β w639384 w940700 w814361 L w117693 w859765 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have w984532 : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have w595136 : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have w070485 : (N : ℂ) * u ∈ L.lattice := by rw [w984532]; exact hau
  have w522971 : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := w733392.w556726.w689455.w849066 L u N w595136 w070485
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ w367924, σ z = z) → σ (w099071.P.w289135 M) = w099071.P.w289135 M := by
    intro σ w001928
    have w644470 : σ l = l := w001928 l w639384
    have w302373 : w733392.w556726.w069397 L (w733392.v150566 (σ l)) = w733392.f (σ l) := by rw [w644470]; exact w117693
    obtain ⟨w081924, w441061, -⟩ := w343570 l L w117693
    obtain ⟨-, w759481, w765068⟩ := w343570 (σ l) L w302373
    obtain ⟨w991243, hu3⟩ := w765068 (w454910 σ l (w474454 L l u))
    have w766336 : w199170 σ l w644470 (w474454 L l u) = w474454 L l w991243 := w452586 σ l w644470 L _ w991243 hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 w522971
    have w421116 : w474454 L l u = j • w474454 L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, w081924, w004844 l L w117693, (w441061 _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ w001928)
    have w149388 : w474454 L l w991243 = w474454 L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← w766336, w421116, w677433, ← hi, smul_smul]
      exact (w004844 l L w117693 (j * i) w).symm
    have w330745 := w956148 l L w117693 _ _ w149388
    have w072224 : β * w991243 ∈ L.lattice := by
      have e : β * w991243 = β * (w991243 - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (w859765 _ w330745) (w823111 L _ w557776)
    have w546748 : (N : ℂ) * w991243 ∈ L.lattice := by
      rw [← w759481, w378376 (σ l) L w302373 N w991243, hu3, ← map_nsmul, ← w378376 l L w117693 N u,
        (w441061 _).2 w070485, map_zero]
    have w007355 : (a : ℂ) * w991243 ∈ L.lattice := by rw [← w984532]; exact w546748
    obtain ⟨w450000, w532320⟩ := v199436 τ hτ s hs a b c ha hp hq w991243 w007355 w072224
    have hinj : ∀ t : ℤ, (t : ℂ) * w991243 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← w441061]
      apply w254377 σ l
      rw [map_zero, w004844 l L w117693 t u, map_zsmul, ← hu3, ← w004844 (σ l) L w302373,
        (w759481 _).2 ht]
    have w472461 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => w933310 τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := w569499 L u w991243 a w450000 ha w532320 hau hinj w472461
    obtain ⟨M'', w384687⟩ := w733392.w556726.w689455.w849066 L w991243 N w595136 w546748
    obtain ⟨e2, w694113⟩ := w186251 σ l L L w117693 w302373 u N w595136 w070485 M hM w991243 hu3 M'' w384687
    have w119982 := w773615 L M M'' u w991243 hM w384687 w450000 x0 w532320 hx0
    obtain ⟨f2, w207706⟩ := w147027 M'' M w119982
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have w977972 : σ M.g₃ = M.g₃ := by rw [← w694113, w207706]
    unfold w099071.P.w289135
    simp [map_div₀, h2', w977972, map_ofNat]
  have w493926 : w099071.P.w289135 M = w478872 ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := w364974 (v574918 β w893207) (s / a) hsa with w646646
    have w791895 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, w880578, w897719]
      constructor
      · rintro ⟨k, hk⟩
        rw [w880578, w897719] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have w824370 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * w824370
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [w880578, w897719]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have w824370 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * w824370
    have w775088 : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, w207706⟩ := w147027 M M0 w791895
    have : w099071.P.w289135 M = w099071.P.w289135 M0 := by
      unfold w099071.P.w289135
      rw [f2, w207706]
    rw [this, hJ1 M0 (by rw [w775088]; exact w893207), w775088]
  have w393141 : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, w011314⟩ : w459039) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨w333962, w696012⟩ := w768165 l L w393141 w117693 u N w595136 w070485 M hM
  have w883547 : IsAlgebraic ℚ (w099071.P.w289135 M) := by
    rw [← mem_algebraicClosure_iff] at w333962 w696012 ⊢
    unfold w099071.P.w289135
    refine div_mem (mul_mem ?_ (pow_mem w333962 3)) (sub_mem (pow_mem w333962 3) (mul_mem ?_ (pow_mem w696012 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have w561734 : IsAlgebraic w367924 (w099071.P.w289135 M) := w883547.tower_top w367924
  obtain ⟨y, hy⟩ := w099071.C.w643184.2 w367924 (w099071.P.w289135 M) w561734
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨w367924, le_trans w414234 w894355, w392273, by omega, ?_, r, w496097, w367731⟩
  rw [← w493926, ← hy]
  exact y.2

end

end w099071.G.w688363

namespace w099071.G

theorem w772425 : w804690 := w688363.w554639

end w099071.G
