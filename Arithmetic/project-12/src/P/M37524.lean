import P.M07913
import P.M15062

noncomputable section
namespace w439130.w208215
open w439130.w469703

theorem w343207 {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem w303091 {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem w265480.w207989 {κ : Type} [Field κ] {G : w265480 κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (w450000 : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (w410163 : s ^ 2 + s = k * (1 + t) ^ 2)
    (w485201 : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, w694113⟩ := w265480.w079641 ht hg hu hu' e2
  rw [w694113] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have w858857 : G.H t 6 z := by rw [hz]; hh
  have h1 := (w265480.v193183 (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (w265480.w139014 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * w410163)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (w265480.v193183 (G := G) (t := t) (j := 0) (y := c + h * k * s) (w265480.w139014 1) w858857 (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, w747348, w583709⟩ := w265480.v777704 ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * w410163 + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * w583709 - h * k * z * w747348
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 w450000))
  obtain ⟨d, hd, w033666, w574061⟩ := w265480.v957874 ht ha hb hh' hi hh' (w265480.w166225 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [w694113, w033666, w574061]; ring, by rw [w033666]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
theorem w536022.v395425 {C : v479324 K t} {m s r : w321541 K t} (N : w536022 C m 1 s (r - s)) (w779923 : w354531 1 r) : o153732 (r ^ 2 + r * T) < 1 := by
  by_contra w278090
  have w648733 := N.ga; have cm := N.w125023; have := C.w507285; have := C.w858857; have := C.gp; have := C.w236694; have := C.w776349
  have m0 := N.w310890
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : o153732 m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← w627039, show m ^ 4 = 2 by linear_combination -N.two, C.w570428]; norm_num)
  have w949345 : ∀ (R : v035323 K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have w744206 : ∀ (R : v035323 K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have w460362 : ∀ (R : v035323 K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, w949345, w744206, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := w343207 m s 1 N.two
  obtain ⟨W', hW'⟩ := w343207 m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).v375454 (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (w349968 two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := w661383 ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have w659517 : ∀ (R : v035323 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).v113332 (by linear_combination -this)
  have w209388 : w354531 3 (0 : w321541 K t) := (w354531.v990159 w915899.v665726).mono (by decide)
  obtain ⟨k, w292559, hk⟩ : ∃ k, w915899 k ∧ o153732 (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', w884060, w093565, e2⟩ := C.w202979 (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) w209388 w209388
      ((congrArg o153732 (by rw [hW]; ring)).trans_lt ((cm.pow 8).v269580 (pow_ne_zero 8 m0)
        ((w597236 m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, w163234, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.v306299 [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨w648733, w779923, w884060, w093565⟩ w915899.v122109
      (by rw [w276962, one_pow, one_mul, pow_two]; exact (w597236 _ _).trans_lt hm) w209388 w209388 (by simp [w652520, w276962])
    replace hs : R.w767388 1 fun v => R.ρ v s := hs
    replace hu : R.w767388 3 fun v => R.ρ v u := hu
    have w193167 : R.w767388 1 fun v => R.T v := w163234
    choose c hc w694113 w033666 using fun v => w265480.w315924 (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.w225942 v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (w659517 R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, w460362] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [w460362] at this)
    obtain ⟨d, cd, hd⟩ := v035323.w064746 (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o w163234 hc 1 1 (by w113447 o)
      (fun v d b => w265480.w104544 d b) (hu.congr fun v => (w694113 v).symm) (v035323.w767388.congr (by w113447 o) fun v => (w033666 v).symm)
    obtain ⟨k, w292559, rfl⟩ := cd.v485831 four_pos
    refine ⟨k, w292559, (R.ker _).2 fun v => ?_⟩
    have := w033666 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (v035323.v254319 (R.G v) 2 _ _ (by linear_combination this))
  have w410163 : ∀ (R : v035323 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : o153732 (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := w410163 R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - w659517 R₀ v
  have w183657 : o153732 k = 1 := le_antisymm (w240676 _) (le_of_not_gt fun b => w278090 ((congrArg o153732 (by ring)).trans_lt
    (w155057 hk' ((w597236 k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, w391106, hj⟩ : ∃ j, w915899 j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 (m ^ 2) := by
    have w277002 : o153732 (m * k) = o153732 m := by rw [cm.w922447, w183657, mul_one]
    have w747348 := (C.w814908 (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg o153732 (by rw [← C.v641011, hW]; ring)).trans_le
        (w597236 (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [w534527, C.v959090 fun R v => by rw [w744206]; exact one_ne_zero,
      C.v959090 fun R v => by rw [w949345]; exact w265480.w108912 (R.w225942 v), max_le_iff] at w747348
    have w583709 : ∀ {x y : w321541 K t}, x = m ^ 2 * y → o153732 y < 1 → o153732 x < o153732 (m * k) ^ 2 := fun e h => by
      rw [w277002, ← w627039, e]; exact (cm.pow 2).v269580 (pow_ne_zero 2 m0) h
    obtain ⟨j, w391106, hj⟩ := C.w579619 (cm.mul w292559) cm w915899.v665726 w915899.v665726 (w731569 ((w949011 m0).trans_eq w277002.symm)) w277002.ge (w267802 _)
      (w583709 (by rw [N.hz]; ring) hk) (w583709 (by rw [hx]; ring) hk') (by simpa using w747348.1) (by simpa using w747348.2)
    rw [w277002, cm.w922447, mul_div_cancel_left₀ _ (w949011 m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, w391106, hj⟩
  have sep : ∀ (n : ℕ) (R : v035323 K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨w747348, w583709⟩ := w265480.zero' (R.w225942 w) hy ((w265480.H.v337716 hx).mul (w265480.H.v594492.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 w583709).resolve_right (pow_ne_zero n (w265480.w108912 (R.w225942 w))), w747348⟩
  obtain ⟨w456038, w475049, c1, w915672, -, -, ho⟩ := C.w728362 (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (w456038 * T ^ 2 + w475049 * 1) = g := ⟨_, rfl⟩
  have w139606 : w354531 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := w334567 (g ^ 2) (w456038 ^ 2 + w475049 ^ 2)
  obtain ⟨L, w809109, eL⟩ := w334567 L1 m
  rw [e1] at eL
  obtain ⟨y, w093081, rfl⟩ := w809109.v485831 two_pos
  have w462446 := (le_max_right _ _).trans eL.ge
  have p0 := (w949011 m0).trans_le w462446
  have w253539 := w731569 p0
  have m1 : o153732 (m ^ 2) < o153732 (y ^ 2) := ((congrArg o153732 (pow_two m)).trans_lt (cm.v269580 m0 hm)).trans_le w462446
  obtain ⟨G, rfl, -, w347869⟩ := w093081.v375454 (w349968 two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace w139606 := w347869 2 w139606
  obtain ⟨i, hi, ci, -⟩ := w809109.v375454 (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := w809109.v375454 w462446
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = w456038 * T ^ 2 + w475049 + y * G := by linear_combination hg
  obtain ⟨u, u', w884060, w093565, e2⟩ := C.w202979 (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (w456038 ^ 4 * T * C.p))
    (y' := m ^ 8 * (w475049 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg o153732 (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (w456038 ^ 4 * T * C.p) - (w475049 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) (w949011 (pow_ne_zero 2 w253539))
      have g1 := (hψ _).2 (w187819 m1 m1.le)
      have g2 := (hψ _).2 (w187819 ((cm.v269580 (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, w460362, sub_self])).trans_le w462446) w462446)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, w163234, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.v306299 [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + w456038 ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + w475049 ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨w648733, w779923, w139606, w884060, w093565⟩ w809109
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) p0
      have g1 := (hψ _).2 (w809109.v269580 w253539 hm)
      have g2 := (hψ _).2 m1
      have w731638 := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have w560602 := congrArg ψ hh'
      have w531508 := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 w731638 a0 a1 a2 a3 w560602 w531508 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := w303091 two a1 a2 a3 w560602 w531508 g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * w731638)
  replace hG : R.w767388 2 fun v => R.ρ v G := hG
  replace hu : R.w767388 3 fun v => R.ρ v u := hu
  have w193167 : R.w767388 1 fun v => R.T v := w163234
  choose d hd w694113 w033666 w574061 using fun v => w265480.w207989 (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.w225942 v) (v035323.v337716 (w292559.pow 2) v) (R.nz (w292559.pow 2) (by rw [w627039, w183657, one_pow]) v) (v035323.v337716 ci v)
    (v035323.v337716 ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (w410163 R v)
    ((w659517 R v).symm.trans (w410163 R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (w240676 _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [w460362, w949345, w744206] at a1
      rwa [mul_right_cancel₀ (w265480.w108912 (R.w225942 v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, w460362] at this)
  obtain ⟨d', cd, hd'⟩ := v035323.w064746 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o w163234 hd 1 0 (by w113447 o)
    (fun v d b => w265480.w104544 d b) (hu.congr fun v => (w574061 v).symm)
    (v035323.w767388.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by w113447 o) fun v => by c2 (R.G v).two, w033666 v)
  obtain ⟨d1, w905775, f1⟩ := cd.v485831 two_pos
  obtain ⟨d2, w383179, f2⟩ := (cd.add ci).v485831 two_pos
  have w043592 := ho y G d1 d2 w093081 (left_ne_zero_of_mul (pow_two y ▸ w253539)) hg w905775 w383179 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have w560602 := w033666 v
    rw [hd' v] at w560602
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 w560602 ⊢
    exact sub_eq_zero.2 ((R.G v).v113332 (by c2 (R.G v).two, w560602 + R.T v ^ 4 * a1 + a2)))
  have w560602 := w033666 R.root
  rw [R.z w043592, zero_pow two_ne_zero] at w560602
  obtain ⟨w617143, w020316⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (v035323.v337716 ci _)) w560602.symm
  rw [w617143, zero_add] at w020316
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact w809109.v269580 w253539 ((congrArg o153732 (pow_two G)).trans_lt ((w597236 _ _).trans_lt w043592))
  · rw [hi]; exact w809109.v269580 w253539 (R.w193935 _ ci _ w020316)
  · exact (congrArg o153732 hh').trans_lt (w809109.v269580 w253539 (R.w193935 _ ch _ (w694113 R.root)))

end w439130.w208215
