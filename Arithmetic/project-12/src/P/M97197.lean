import P.M57971

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

def w732858 {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem w529724 {B : Type} [CommRing B] (x t z w617143 w020316 al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : w617143 ^ 8 = -1)
    (h2 : w020316 ^ 8 = -1) (ha : al ^ 4 = 2) :
    w732858 al (x ^ 2 + (w617143 * t) ^ 2 - al * (z * w020316)) (z * w020316) (x * (w617143 * t)) =
      w732858 al (z ^ 2 + w020316 ^ 2 - al * (x * (w617143 * t))) (x * (w617143 * t)) (z * w020316) := by
  unfold w732858
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * w020316) ^ 4 - (x * (w617143 * t)) ^ 4) * ha

theorem w577363 {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (w617143 w020316 al : F) (h1 : w617143 ^ 8 = -1)
    (h2 : w020316 ^ 8 = -1) (ha : al ^ 4 = 2) (w087246 : a 0 ^ 2 + (w617143 * a 1) ^ 2 - al * (a 2 * w020316) = 0)
    (w105579 : a 2 ^ 2 + w020316 ^ 2 - al * (a 0 * (w617143 * a 1)) = 0) : w619517 (w982453 a) := by
  refine ⟨1, al, a 0, w617143 * a 1, a 2, w020316, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w982453]
  · simp [w982453, mul_pow, h1]
  · simp [w982453]
  · simp [w982453, h2, h3]
  · linear_combination w087246
  · linear_combination w105579

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t

theorem w188784 {z : A} (hz : z ^ 8 = -1) : o153732 z = 1 := by
  have := congrArg o153732 hz
  rw [w627039, w534527, w276962] at this
  exact (pow_eq_one_iff_of_nonneg (w267802 z) (by norm_num)).1 this

theorem w559717 (C : v479324 K t) {al : A} (ha : al ^ 4 = 2) : o153732 al ^ 4 = 1 / 2 ∧ 0 < o153732 al ∧ 1 / 2 < o153732 al ^ 2 := by
  have w886459 : o153732 al ^ 4 = 1 / 2 := by rw [← w627039, ha, C.w570428]
  have s0 : 0 < o153732 al := by
    rcases (w267802 al).lt_or_eq with h | h
    · exact h
    · rw [← h] at w886459; norm_num at w886459
  have s1 := w240676 al
  refine ⟨w886459, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (o153732 al), mul_nonneg (sq_nonneg (o153732 al)) (sub_nonneg.2 h)]

theorem w862369 (C : v479324 K t) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) (R : v035323 K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem w549969 (C : v479324 K t) {w617143 w020316 al w413276 w565278 : A} (c1 : w915899 w617143) (c2 : w915899 w020316) (w032096 : w915899 al)
    (h1 : w617143 ^ 8 = -1) (h2 : w020316 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1)
    (e1 : w413276 = C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * w020316)) (e2 : w565278 = C.z ^ 2 + w020316 ^ 2 - al * (C.x * (w617143 * T)))
    (w747348 : o153732 w413276 < o153732 (2 * al)) (w583709 : o153732 w565278 < o153732 (2 * al)) : w413276 = 0 ∧ w565278 = 0 := by
  have w507285 := C.w507285
  have w858857 := C.w858857
  have g1 : w354531 2 w413276 := by rw [e1]; gg
  have g2 : w354531 2 w565278 := by rw [e2]; gg
  have e := w529724 C.x T C.z w617143 w020316 al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨w886459, s0, w344415⟩ := w559717 C ha
  have w261273 : o153732 (2 * al) = o153732 al / 2 := by rw [(w915899.v284890 2).w922447, C.w570428]; ring
  by_contra w713276
  obtain ⟨π, w283166, hπ⟩ := w334567 w413276 w565278
  have hp : 0 < o153732 π := by
    rw [hπ]
    by_cases w087246 : w413276 = 0
    · exact (w949011 fun w105579 => w713276 ⟨w087246, w105579⟩).trans_le (le_max_right _ _)
    · exact (w949011 w087246).trans_le (le_max_left _ _)
  have w837908 : π ≠ 0 := w731569 hp
  have hm : o153732 π < o153732 al / 2 := by rw [hπ, ← w261273]; exact max_lt w747348 w583709
  obtain ⟨w087246, w180622, -, w509838⟩ := w283166.v375454 ((le_max_left _ _).trans_eq hπ.symm : o153732 w413276 ≤ o153732 π)
  obtain ⟨w105579, w651116, -, w330834⟩ := w283166.v375454 ((le_max_right _ _).trans_eq hπ.symm : o153732 w565278 ≤ o153732 π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * w020316) ^ 3 * w087246 - (C.x * (w617143 * T)) ^ 3 * w105579) =
      -((2 ^ 3 * al * π) * ((C.x * (w617143 * T)) * (C.z * w020316) ^ 2 * w105579 - (C.z * w020316) * (C.x * (w617143 * T)) ^ 2 * w087246) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * w020316) ^ 2 * w087246 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w105579 ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * w020316) ^ 2 * w105579 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w087246 ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * w020316) * w087246 ^ 3 - (C.x * (w617143 * T)) * w105579 ^ 3) +
        π ^ 4 * (w087246 ^ 4 - w105579 ^ 4)) := by
    rw [w180622, w651116] at e
    unfold w732858 at e
    linear_combination e
  have w148024 : w915899 (2 ^ 2 * al ^ 3 * π) := (((w915899.v284890 2).pow 2).mul (w032096.pow 3)).mul w283166
  have w905775 : o153732 (2 ^ 2 * al ^ 3 * π) = o153732 al ^ 3 * o153732 π / 4 := by
    rw [(((w915899.v284890 2).pow 2).mul (w032096.pow 3)).w922447, ((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]; ring
  have t1 : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (w597236 _ _).trans_lt ?_
    rw [(((w915899.v284890 2).pow 3).mul w032096).w922447, ((w915899.v284890 2).pow 3).w922447, w627039, C.w570428]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 w344415)]
  have t2 : ∀ g, o153732 ((2 * al ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (w597236 _ _).trans_lt ?_
    rw [((w915899.v284890 2).mul (w032096.pow 2)).w922447, (w915899.v284890 2).w922447, w627039, w627039, C.w570428]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < o153732 al - 2 * o153732 π)]
  have w823203 : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (w597236 _ _).trans_lt ?_
    rw [((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]
    have : o153732 π < o153732 al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 w344415)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have w748634 : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (w597236 _ _).trans_lt ?_
    rw [(((w915899.v284890 2).pow 2).mul w032096).w922447, ((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < o153732 al - o153732 π)
      (by linarith : (0 : ℝ) < o153732 al + o153732 π))]
  have w874698 : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (w597236 _ _).trans_lt ?_
    rw [w627039]
    have hd : (0 : ℝ) < o153732 al / 2 - o153732 π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : o153732 ((C.z * w020316) ^ 3 * w087246 - (C.x * (w617143 * T)) ^ 3 * w105579) < 1 := by
    refine w148024.w815567 ?_
    rw [key, w534527, w905775]
    exact w155057 (w155057 (w155057 (w155057 (t1 _) (t2 _)) (w823203 _)) (w748634 _)) (w874698 _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, w087246), (2, w105579)] ⟨w509838 2 g1, w330834 2 g2⟩
  have w277309 : ∀ v, R.ρ v w087246 = 0 ∧ R.ρ v w105579 = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, w337609⟩ := w862369 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, w337609, one_mul] at e0
    have n1 : R.ρ v w617143 ≠ 0 := R.nz c1 (w188784 h1) v
    have w570428 : R.ρ v w020316 ≠ 0 := R.nz c2 (w188784 h2) v
    have w450000 := w265480.v665726 (y := R.ρ v w020316 ^ 3 * R.ρ v w087246) (x := R.ρ v w617143 ^ 3 * R.ρ v w105579) (R.w225942 v) (w265480.w139014 6)
      ((w265480.H.v337716 (pow_mem (v035323.v337716 (R := R) c1 v) 3)).mul (r2.1 v))
      ((w265480.H.v337716 (pow_mem (v035323.v337716 (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have w475049 : R.ρ v w105579 = 0 := (mul_eq_zero.1 w450000).resolve_left (pow_ne_zero 3 n1)
    rw [w475049, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 w570428), w475049⟩
  have l1 : o153732 w413276 < o153732 π := by rw [w180622]; exact w283166.v269580 w837908 ((R.ker w087246).2 fun v => (w277309 v).1)
  have w079641 : o153732 w565278 < o153732 π := by rw [w651116]; exact w283166.v269580 w837908 ((R.ker w105579).2 fun v => (w277309 v).2)
  have := max_lt l1 w079641
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem w152978 (C : v479324 K t) {w617143 w020316 : A} (c1 : w915899 w617143) (c2 : w915899 w020316) (h1 : w617143 ^ 8 = -1) (h2 : w020316 ^ 8 = -1)
    (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) :
    o153732 (C.z * w020316) = 1 ∧ o153732 (C.x * (w617143 * T)) = 1 := by
  constructor
  · have := C.v959090 (u := C.z * w020316) (g := 1) fun R v => by
      rw [map_mul, (w862369 C hx hz R v).2, one_mul]; exact R.nz c2 (w188784 h2) v
    simpa [w276962] using this
  · have := C.v959090 (u := C.x * (w617143 * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (w862369 C hx hz R v).1]
      exact mul_ne_zero (w265480.w108912 (R.w225942 v)) (mul_ne_zero (R.nz c1 (w188784 h1) v) (w265480.w108912 (R.w225942 v)))
    simpa [w276962] using this

theorem w120743 {π Q e w : A} (w283166 : w915899 π) (ce : w915899 e) (hw : o153732 w = 1) (hQ : o153732 Q ≤ o153732 π)
    (h : o153732 (Q - e * w) < o153732 π) : ∃ q f, Q = π * q ∧ e = π * f ∧ w915899 f ∧ o153732 (q - f * w) < 1 := by
  have he : o153732 e ≤ o153732 π := by
    have : o153732 (e * w) ≤ o153732 π := by
      have := w761099 hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.w922447, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := w283166.v375454 he
  obtain ⟨q, rfl, -, -⟩ := w283166.v375454 hQ
  refine ⟨q, f, rfl, rfl, cf ce, w283166.w815567 ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem w472308 {s m : ℝ} (s0 : 0 < s) (w344415 : 1 / 2 < s ^ 2) (w886459 : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (w387345 : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 w344415)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have w271595 : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem w171944 (C : v479324 K t) {w617143 w020316 al e1 e2 : A} (c1 : w915899 w617143) (c2 : w915899 w020316) (w032096 : w915899 al) (w192488 : w915899 e1)
    (w737882 : w915899 e2) (h1 : w617143 ^ 8 = -1) (h2 : w020316 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1)
    (hz : o153732 (C.z - 1) < 1) (w747348 : o153732 (al * e1) < o153732 (2 : A)) (w583709 : o153732 (al * e2) < o153732 (2 : A))
    (r1 : o153732 (C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * w020316) - e1 * (C.z * w020316)) < o153732 (2 * al))
    (r2 : o153732 (C.z ^ 2 + w020316 ^ 2 - al * (C.x * (w617143 * T)) - e2 * (C.x * (w617143 * T))) < o153732 (2 * al)) :
    ∃ w247127 w187560 : A, w915899 w247127 ∧ w915899 w187560 ∧ w247127 ^ 8 = -1 ∧ w187560 ^ 8 = -1 ∧ C.x ^ 2 + (w247127 * T) ^ 2 - al * (C.z * w187560) = 0 ∧
      C.z ^ 2 + w187560 ^ 2 - al * (C.x * (w247127 * T)) = 0 := by
  have w507285 := C.w507285
  have w858857 := C.w858857
  obtain ⟨w886459, s0, w344415⟩ := w559717 C ha
  have w261273 : o153732 (2 * al) = o153732 al / 2 := by rw [(w915899.v284890 2).w922447, C.w570428]; ring
  have w097451 : w915899 (2 * al) := (w915899.v284890 2).mul w032096
  have s1 : o153732 al < 1 := by nlinarith [w240676 al]
  obtain ⟨w827369, w535036⟩ := w152978 C c1 c2 h1 h2 hx hz
  set w413276 := C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * w020316) with w810455
  set w565278 := C.z ^ 2 + w020316 ^ 2 - al * (C.x * (w617143 * T)) with w273595
  have g1 : w354531 2 w413276 := by rw [w810455]; gg
  have g2 : w354531 2 w565278 := by rw [w273595]; gg
  have e := w529724 C.x T C.z w617143 w020316 al C.eq h1 h2 ha
  rw [← w810455, ← w273595] at e
  have w274854 : o153732 e1 < 1 / (2 * o153732 al) := by
    rw [w032096.w922447, C.w570428] at w747348; rw [lt_div_iff₀ (by positivity)]; linarith
  have w651994 : o153732 e2 < 1 / (2 * o153732 al) := by
    rw [w032096.w922447, C.w570428] at w583709; rw [lt_div_iff₀ (by positivity)]; linarith
  have w094685 : o153732 w413276 < 1 / (2 * o153732 al) := by
    have : o153732 (e1 * (C.z * w020316)) < 1 / (2 * o153732 al) := by rw [w192488.w922447, w827369, mul_one]; exact w274854
    have hh := w155057 (r1.trans_le (by rw [w261273]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have w423175 : o153732 w565278 < 1 / (2 * o153732 al) := by
    have : o153732 (e2 * (C.x * (w617143 * T))) < 1 / (2 * o153732 al) := by rw [w737882.w922447, w535036, mul_one]; exact w651994
    have hh := w155057 (r2.trans_le (by rw [w261273]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (o153732 w413276) (o153732 w565278)) (o153732 (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := w549969 C c1 c2 w032096 h1 h2 ha hx hz w810455 w273595 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨w617143, w020316, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨w087246, f1, w180622, -, w066783, d1⟩ := w120743 w097451 w192488 w827369 ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨w105579, f2, w651116, -, w681229, d2⟩ := w120743 w097451 w737882 w535036 ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * w020316) ^ 2 * w087246 * (C.z * w020316 + w087246) - (C.x * (w617143 * T)) ^ 2 * w105579 * (C.x * (w617143 * T) + w105579)) +
        (2 * (w087246 ^ 4 - w105579 ^ 4) + 2 ^ 2 * ((C.z * w020316) * w087246 ^ 3 - (C.x * (w617143 * T)) * w105579 ^ 3) +
          2 * ((C.z * w020316) ^ 2 * w087246 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w105579 ^ 2) -
          al ^ 2 * ((C.x * (w617143 * T)) ^ 2 * w087246 ^ 2 - (C.z * w020316) ^ 2 * w105579 ^ 2) -
          al ^ 2 * ((C.z * w020316) * (C.x * (w617143 * T)) ^ 2 * w087246 - (C.x * (w617143 * T)) * (C.z * w020316) ^ 2 * w105579))) = 0 := by
      rw [w180622, w651116] at e
      unfold w732858 at e
      linear_combination e - (16 * (w087246 ^ 4 - w105579 ^ 4) + 32 * ((C.z * w020316) * w087246 ^ 3 - (C.x * (w617143 * T)) * w105579 ^ 3) +
        24 * ((C.z * w020316) ^ 2 * w087246 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w105579 ^ 2) +
        8 * ((C.z * w020316) ^ 3 * w087246 - (C.x * (w617143 * T)) ^ 3 * w105579)) * ha
    have w415429 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.w185156)
    have w942729 : ∀ g : A, o153732 (2 * g) < 1 := fun g => (w597236 _ _).trans_lt (by rw [C.w570428]; norm_num)
    have w988386 : ∀ g : A, o153732 (2 ^ 2 * g) < 1 := fun g => (w597236 _ _).trans_lt (by rw [w627039, C.w570428]; norm_num)
    have w328850 : ∀ g : A, o153732 (al ^ 2 * g) < 1 := fun g => (w597236 _ _).trans_lt (by
      rw [w627039]; nlinarith [w267802 al])
    have hw : o153732 ((C.z * w020316) ^ 2 * w087246 * (C.z * w020316 + w087246) - (C.x * (w617143 * T)) ^ 2 * w105579 * (C.x * (w617143 * T) + w105579)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left w415429, w534527]
      exact w376164 (w376164 (w155057 (w155057 (w942729 _) (w988386 _)) (w942729 _)) (w328850 _)) (w328850 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have w791086 := R.z d1 v
    have w376330 := R.z d2 v
    obtain ⟨ex, w337609⟩ := w862369 C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, w337609, one_mul] at e0 w791086 w376330
    rw [sub_eq_zero.1 w791086, sub_eq_zero.1 w376330] at e0
    have n1 : R.ρ v w617143 ≠ 0 := R.nz c1 (w188784 h1) v
    have w570428 : R.ρ v w020316 ≠ 0 := R.nz c2 (w188784 h2) v
    have w450000 := w265480.v665726 (y := R.ρ v w020316 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v w617143 ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.w225942 v) (w265480.w139014 8)
      (w265480.H.v337716 (mul_mem (pow_mem (v035323.v337716 (R := R) c1 v) 4) (mul_mem (v035323.v337716 (R := R) w681229 v)
        (add_mem (one_mem _) (v035323.v337716 (R := R) w681229 v)))))
      (w265480.H.v337716 (mul_mem (pow_mem (v035323.v337716 (R := R) c2 v) 4) (mul_mem (v035323.v337716 (R := R) w066783 v)
        (add_mem (one_mem _) (v035323.v337716 (R := R) w066783 v))))) (by linear_combination e0) (by norm_num)
    have w475049 := (mul_eq_zero.1 w450000).resolve_left (pow_ne_zero 4 n1)
    have w456038 : R.ρ v w020316 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v w617143 ^ 4 * w475049
    have k1' := (mul_eq_zero.1 w456038).resolve_left (pow_ne_zero 4 w570428)
    have ch : ∀ f q w : A, w915899 f → o153732 (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        o153732 q < 1 ∨ o153732 (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have w086941 : o153732 f < 1 := R.w193935 f cf v k
        have := w155057 d ((w597236 f w).trans_lt w086941)
        rwa [sub_add_cancel] at this
      · right
        have w086941 : o153732 (1 + f) < 1 := R.w193935 (1 + f) (w915899.v122109.add cf) v (by rw [map_add, map_one]; exact k)
        have := w155057 d ((w597236 (1 + f) w).trans_lt w086941)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have w022418 : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨w187560, w620071, w503105, w098041, w887293⟩ : ∃ w187560 : A, w915899 w187560 ∧ w187560 ^ 8 = -1 ∧ w187560 ^ 2 = w020316 ^ 2 ∧
        o153732 (C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * w187560)) < o153732 (2 * al) := by
      rcases ch _ _ _ w066783 d1 k1' with h | h
      · exact ⟨w020316, c2, h2, rfl, by rw [← w810455, w180622]; exact w097451.v269580 (w731569 (by rw [w261273]; linarith)) h⟩
      · refine ⟨-w020316, c2.v480196, w022418 h2, neg_sq w020316, ?_⟩
        rw [show C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * -w020316) = w413276 + 2 * al * (C.z * w020316) by rw [w810455]; ring, w180622,
          show 2 * al * w087246 + 2 * al * (C.z * w020316) = 2 * al * (w087246 + C.z * w020316) by ring]
        exact w097451.v269580 (w731569 (by rw [w261273]; linarith)) h
    obtain ⟨w247127, w350398, hw1, w955569, w493100⟩ : ∃ w247127 : A, w915899 w247127 ∧ w247127 ^ 8 = -1 ∧ w247127 ^ 2 = w617143 ^ 2 ∧
        o153732 (C.z ^ 2 + w020316 ^ 2 - al * (C.x * (w247127 * T))) < o153732 (2 * al) := by
      rcases ch _ _ _ w681229 d2 w475049 with h | h
      · exact ⟨w617143, c1, h1, rfl, by rw [← w273595, w651116]; exact w097451.v269580 (w731569 (by rw [w261273]; linarith)) h⟩
      · refine ⟨-w617143, c1.v480196, w022418 h1, neg_sq w617143, ?_⟩
        rw [show C.z ^ 2 + w020316 ^ 2 - al * (C.x * (-w617143 * T)) = w565278 + 2 * al * (C.x * (w617143 * T)) by rw [w273595]; ring, w651116,
          show 2 * al * w105579 + 2 * al * (C.x * (w617143 * T)) = 2 * al * (w105579 + C.x * (w617143 * T)) by ring]
        exact w097451.v269580 (w731569 (by rw [w261273]; linarith)) h
    have s1' : (w247127 * T) ^ 2 = (w617143 * T) ^ 2 := by rw [mul_pow, mul_pow, w955569]
    obtain ⟨a1, a2⟩ := w549969 C w350398 w620071 w032096 hw1 w503105 ha hx hz rfl rfl (by rw [s1']; exact w887293)
      (by rw [w098041]; exact w493100)
    exact ⟨w247127, w187560, w350398, w620071, hw1, w503105, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, w283166, hπ⟩ := w334567 w413276 w565278
    have hp : o153732 (2 * al) < o153732 π := hπ ▸ hM
    have hp0 : 0 < o153732 π := (w267802 _).trans_lt hp
    have w837908 : π ≠ 0 := w731569 hp0
    have hm1 : o153732 π < 1 / (2 * o153732 al) := by rw [hπ]; exact max_lt w094685 w423175
    rw [w261273] at hp
    have w387345 : 2 * o153732 al * o153732 π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨w087246, f1, w180622, -, w066783, d1⟩ := w120743 w283166 w192488 w827369 ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [w261273]; exact hp))
    obtain ⟨w105579, f2, w651116, -, w681229, d2⟩ := w120743 w283166 w737882 w535036 ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [w261273]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * w020316) ^ 2 * w087246 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w105579 ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * w020316) ^ 3 * w087246 - (C.x * (w617143 * T)) ^ 3 * w105579) +
          (2 ^ 3 * al * π) * ((C.x * (w617143 * T)) * (C.z * w020316) ^ 2 * w105579 - (C.z * w020316) * (C.x * (w617143 * T)) ^ 2 * w087246) +
          (2 ^ 2 * π ^ 2) * ((C.z * w020316) ^ 2 * w105579 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w087246 ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * w020316) * w087246 ^ 3 - (C.x * (w617143 * T)) * w105579 ^ 3) + π ^ 4 * (w087246 ^ 4 - w105579 ^ 4)) := by
      rw [w180622, w651116] at e
      unfold w732858 at e
      linear_combination e
    have w833170 : w915899 (2 * al ^ 2 * π ^ 2) := ((w915899.v284890 2).mul (w032096.pow 2)).mul (w283166.pow 2)
    have w550517 : o153732 (2 * al ^ 2 * π ^ 2) = o153732 al ^ 2 * o153732 π ^ 2 / 2 := by
      rw [((w915899.v284890 2).mul (w032096.pow 2)).w922447, (w915899.v284890 2).w922447, w627039, w627039, C.w570428]; ring
    have u1 : ∀ g, o153732 ((2 ^ 2 * al ^ 3 * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (w597236 _ _).trans_lt ?_
      rw [(((w915899.v284890 2).pow 2).mul (w032096.pow 3)).w922447, ((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]
      linarith only [(w472308 s0 w344415 w886459 hp w387345 (w240676 π)).1]
    have w780697 : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (w597236 _ _).trans_lt ?_
      rw [(((w915899.v284890 2).pow 3).mul w032096).w922447, ((w915899.v284890 2).pow 3).w922447, w627039, C.w570428]
      linarith only [(w472308 s0 w344415 w886459 hp w387345 (w240676 π)).2.1]
    have w991243 : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (w597236 _ _).trans_lt ?_
      rw [((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]
      linarith only [(w472308 s0 w344415 w886459 hp w387345 (w240676 π)).2.2.1]
    have u4 : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (w597236 _ _).trans_lt ?_
      rw [(((w915899.v284890 2).pow 2).mul w032096).w922447, ((w915899.v284890 2).pow 2).w922447, w627039, w627039, C.w570428]
      linarith only [(w472308 s0 w344415 w886459 hp w387345 (w240676 π)).2.2.2.1]
    have w801816 : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (w597236 _ _).trans_lt ?_
      rw [w627039]
      linarith only [(w472308 s0 w344415 w886459 hp w387345 (w240676 π)).2.2.2.2]
    have hw : o153732 (3 * ((C.z * w020316) ^ 2 * w087246 ^ 2 - (C.x * (w617143 * T)) ^ 2 * w105579 ^ 2)) < 1 := by
      refine w833170.w815567 ?_
      rw [key, w534527, w550517]
      exact w155057 (w155057 (w155057 (w155057 (u1 _) (w780697 _)) (w991243 _)) (u4 _)) (w801816 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have w791086 := R.z d1 v
    have w376330 := R.z d2 v
    have w205091 : R.ρ v (2 : A) = 0 := R.z (by rw [C.w570428]; norm_num) v
    have w080042 : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, w205091, add_zero]
    obtain ⟨ex, w337609⟩ := w862369 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, w337609, one_mul, w080042] at e0 w791086 w376330
    rw [sub_eq_zero.1 w791086, sub_eq_zero.1 w376330] at e0
    have w694113 := (R.G v).v113332 (x := R.ρ v w020316 * (R.ρ v f1 * R.ρ v w020316))
      (y := R.T v * (R.ρ v w617143 * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v w617143 * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v w617143 ≠ 0 := R.nz c1 (w188784 h1) v
    have w570428 : R.ρ v w020316 ≠ 0 := R.nz c2 (w188784 h2) v
    have w450000 := w265480.v665726 (y := R.ρ v w020316 ^ 2 * R.ρ v f1) (x := R.ρ v w617143 ^ 2 * R.ρ v f2) (R.w225942 v) (w265480.w139014 4)
      (w265480.H.v337716 (mul_mem (pow_mem (v035323.v337716 (R := R) c1 v) 2) (v035323.v337716 (R := R) w681229 v)))
      (w265480.H.v337716 (mul_mem (pow_mem (v035323.v337716 (R := R) c2 v) 2) (v035323.v337716 (R := R) w066783 v))) (by linear_combination w694113)
      (by norm_num)
    have w475049 := (mul_eq_zero.1 w450000).resolve_left (pow_ne_zero 2 n1)
    have w456038 : R.ρ v w020316 ^ 2 * R.ρ v f1 = 0 := by linear_combination w694113 + (R.T v) ^ 4 * R.ρ v w617143 ^ 2 * w475049
    have k1' := (mul_eq_zero.1 w456038).resolve_left (pow_ne_zero 2 w570428)
    have l1 : o153732 w087246 < 1 := by
      have := w155057 d1 ((w597236 f1 (C.z * w020316)).trans_lt (R.w193935 f1 w066783 v k1'))
      rwa [sub_add_cancel] at this
    have w079641 : o153732 w105579 < 1 := by
      have := w155057 d2 ((w597236 f2 (C.x * (w617143 * T))).trans_lt (R.w193935 f2 w681229 v w475049))
      rwa [sub_add_cancel] at this
    have m1 : o153732 w413276 < o153732 π := by rw [w180622]; exact w283166.v269580 w837908 l1
    have w066881 : o153732 w565278 < o153732 π := by rw [w651116]; exact w283166.v269580 w837908 w079641
    have := max_lt m1 w066881
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end w439130.w208215
