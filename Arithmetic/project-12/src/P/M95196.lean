import P.M51815
import P.M42783
import P.M15062

noncomputable section
namespace w439130.w208215
open w439130.w469703

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t

structure w387038 (C : v479324 K t) (al p q k l r s j : w321541 K t) : Prop where
  w032096 : w915899 al
  cp : w915899 p
  w729349 : w915899 q
  w292559 : w915899 k
  cl : w915899 l
  w391106 : w915899 j
  h2 : al ^ 4 = 2
  one : ∀ (R : v035323 K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  w779923 : w354531 2 r
  w648733 : w354531 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', w354531 3 y ∧ w354531 3 y' ∧ o153732 (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  w570428 : ∃ y y', w354531 3 y ∧ w354531 3 y' ∧ o153732 (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  hw : ∀ (L : List (ℕ × w321541 K t)) (π S y₀ y₁ : w321541 K t), (L.Forall fun q => w354531 q.1 q.2) → w915899 π → o153732 (2 : w321541 K t) ≤ o153732 π →
    w354531 3 y₀ → w354531 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : v035323 K t, R.v753664 L ∧
      ∃ y y', R.w767388 3 y ∧ R.w767388 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  w022064 : ∃ S, o153732 (S ^ 2 - T) < 1
  w802905 : ∀ π g d d', w915899 π → π ≠ 0 → r = π * g → w915899 d → w915899 d' → o153732 (g - (d * T ^ 2 + d' * C.z)) < 1 → o153732 g < 1
  w538570 : ∀ π g d d', w915899 π → π ≠ 0 → s = π * g → w915899 d → w915899 d' → o153732 (g - (d * 1 + d' * (C.x * T))) < 1 → o153732 g < 1

namespace w387038
variable {C : v479324 K t} {al p q k l r s j : w321541 K t} (N : w387038 C al p q k l r s j)
include N
theorem v604374 : al ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using N.h2.symm)
theorem v799560 : o153732 al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem w544015 {y m f g : w321541 K t} (w093081 : w915899 y) (hy : o153732 (al ^ 7) < o153732 y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.w032096; have := N.cp; have := N.w729349; have := N.w292559; have := N.cl; have := N.w391106; have := C.w507285; have := C.w858857
  have lt : o153732 (al ^ 13) < o153732 (al ^ 6 * y) :=
    (congrArg o153732 (by ring)).trans_lt ((N.w032096.pow 6).up (pow_ne_zero 6 N.v604374) hy)
  have key : ∀ {X S V y₀ y₁ : w321541 K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → w354531 3 y₀ → w354531 3 y₁ →
      (∃ z z', w354531 3 z ∧ w354531 3 z' ∧ o153732 (j * X - (T ^ 7 * z + z')) ≤ o153732 (al ^ 13)) →
      ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl w586492 g1 ⟨z, z', w858857, w236694, h⟩
    exact C.w942977 (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg o153732 (by ring)).trans_le (w761099 h (w597236 _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := w756668 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := w078549 N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', w884060, w093565, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', w942977, w457555, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.w570428)
  refine ⟨⟨u, u', w884060, w093565, fun R v => ?_⟩, w, w', w942977, w457555, fun R v => ?_⟩
  · obtain ⟨w747348, w583709, -, w810668, w623347, w355749, w331617, w709898⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [w747348, w583709, w810668, w623347, w355749, w331617, w709898] at this
    c2 (R.G v).two, this
  · obtain ⟨w747348, w583709, w462446, -, w623347, w355749, w331617, w709898⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [w747348, w583709, w462446, w623347, w355749, w331617, w709898] at this
    c2 (R.G v).two, this
theorem w132972 (L : List (ℕ × w321541 K t)) {y m f : w321541 K t} (hL : L.Forall fun q => w354531 q.1 q.2) (w093081 : w915899 y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : v035323 K t, R.v753664 L ∧
      ∃ z z', R.w767388 3 z ∧ R.w767388 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.w032096; have := N.cp; have := N.w729349; have := N.w292559; have := N.cl; have := C.w507285; have := C.w858857
  obtain ⟨W, e⟩ := w397136 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', w858857, w236694, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg o153732 (by linear_combination al ^ 2 * hr - N.h2)).trans_le (w597236 (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', w858857, w236694, fun v => ?_⟩
  obtain ⟨w747348, w583709, -, -, w623347, w355749, w331617, w709898⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [w747348, w583709, w623347, w355749, w331617, w709898] at this
  c2 (R.G v).two, this
theorem w076362 {R : v035323 K t} (o : R.w767388 1 fun _ => 1) (w163234 : R.w767388 1 R.T) {π f g a b d : w321541 K t} {i : ∀ v, R.κ v}
    (w283166 : w915899 π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (w032096 : w915899 a) (w246440 : w915899 b) (cd : w915899 d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.w767388 2 fun v => R.ρ v f) (hg : R.w767388 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    o153732 f < 1 ∧ o153732 g < 1 := by
  have w193167 : R.w767388 1 fun v => R.T v := w163234
  obtain ⟨c, cc, hc⟩ := v035323.w245381 (j := 2) (k := 2) o w163234 hi 0 0
    (v035323.w767388.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by w113447 o) fun v => by c2 (R.G v).two, e2 v)
    (v035323.w767388.congr (y := fun v => R.ρ v f + R.ρ v b) (by w113447 o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.w802905 π f c b w283166 h0 hr cc w246440 ((R.ker _).2 fun v => ?_),
    N.w538570 π g (c + d) a w283166 h0 hs (cc.add cd) w032096 ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem w288800 : o153732 (al ^ 7) < o153732 (al ^ 2) := (congrArg o153732 (by ring)).trans_lt
  ((N.w032096.pow 2).v269580 (pow_ne_zero 2 N.v604374) ((w597236 al (al ^ 4)).trans_lt N.v799560))
theorem v665522 : ∃ m, w915899 m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.w729349; have := N.w292559; have := N.cl
  have w335936 : w915899 (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.w032096.pow 2).v375454 (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := w335936.v375454 h.le
    have w517285 := w335936.w815567 ((congrArg o153732 hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', w884060, w093565, e⟩, -⟩ := N.w544015 (f := θ * r) (g := θ * s) w335936 (N.w288800.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨w884060, w093565⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z w517285, map_one] at this
    exact w265480.w664248 (R.w225942 R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm w335936, hm⟩
theorem w755921 [IsAlgClosed K] : o153732 r < 1 ∧ o153732 s < 1 := by
  have := N.cp; have := N.w729349; have := N.w292559; have := N.cl
  have w930378 : w915899 (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.v665522
  obtain ⟨d, hd, cd, -⟩ := (N.w032096.pow 2).v375454 (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := w930378.v375454 h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.w132972 [] trivial w930378 (mul_one _).symm hθ
    have := e R.root
    rw [R.z (w930378.w815567 ((congrArg o153732 hθ.symm).trans_lt h)), map_one] at this
    exact w265480.w664248 (R.w225942 R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd w930378
  obtain ⟨n, w414245, hn⟩ := (cm.v121055 cd).v485831 four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', w884060, w093565, e1⟩, w, w', w942977, w457555, e2⟩ := N.w544015 (N.w032096.pow 2) N.w288800 hm rfl rfl
  obtain ⟨R, ⟨o, w163234, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', w694113⟩ := N.w132972
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.w779923, N.w648733, w884060, w093565, w942977, w457555⟩ (N.w032096.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.w022064
  replace hr : R.w767388 2 fun v => R.ρ v r := hr
  replace hs : R.w767388 2 fun v => R.ρ v s := hs
  replace hu' : R.w767388 3 fun v => R.ρ v u' := hu'
  replace hw : R.w767388 3 fun v => R.ρ v w := hw
  have w193167 : R.w767388 1 fun v => R.T v := w163234
  choose i hi a ha b hb f1 f2 w207706 w816711 w337210 w182488 using fun v => w265480.w685046 (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.w225942 v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (v035323.v337716 w414245 v) (v035323.v337716 cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := w694113 v; rwa [map_one, one_mul] at this)
  obtain ⟨a', w032096, w986238⟩ := v035323.w245381 (j := 6) (k := 9) o w163234 ha 1 2 (v035323.w767388.congr (by w113447 o) w207706)
    (v035323.w767388.congr (by w113447 o) w816711)
  obtain ⟨b', w246440, w779527⟩ := v035323.w245381 (j := 9) (k := 6) o w163234 hb 2 1 (v035323.w767388.congr (by w113447 o) w337210)
    (v035323.w767388.congr (by w113447 o) w182488)
  exact N.w076362 o w163234 (d := d + a' ^ 2 + b' ^ 2) w915899.v122109 one_ne_zero (one_mul _).symm (one_mul _).symm w032096 w246440 (by cn) hi hr hs
    (fun v => by rw [← w779527 v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← w986238 v, ← w779527 v]; linear_combination f2 v
theorem v957874 [IsAlgClosed K] : o153732 r ≤ o153732 (al ^ 5) ∧ o153732 s ≤ o153732 (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.v665522
  obtain ⟨r1, s1⟩ := N.w755921
  obtain ⟨w223984, -, e1⟩ := w334567 r s
  obtain ⟨y, w093081, e⟩ := w334567 w223984 m
  rw [e1] at e
  have w747348 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have w583709 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : o153732 y ≤ o153732 (al ^ 5) from ⟨w747348.trans h, w583709.trans h⟩
  refine le_of_not_gt fun h => ?_
  have w253539 := w731569 ((w267802 _).trans_lt h)
  obtain ⟨f, hf, -, w341874⟩ := w093081.v375454 w747348
  obtain ⟨g, hg, -, w307474⟩ := w093081.v375454 w583709
  obtain ⟨n, hn, w414245, -⟩ := w093081.v375454 ((le_max_right _ _).trans e.ge)
  replace w414245 := w414245 cm
  obtain ⟨⟨u, u', w884060, w093565, e2⟩, -⟩ := N.w544015 (m := n) (f := f) (g := g) ((N.w032096.pow 2).mul w093081)
    ((congrArg o153732 (by ring)).trans_lt ((N.w032096.pow 2).up (pow_ne_zero 2 N.v604374) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, w163234, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨w341874 _ N.w779923, w307474 _ N.w648733, w884060, w093565⟩
  replace hr : R.w767388 2 fun v => R.ρ v f := hr
  replace hs : R.w767388 2 fun v => R.ρ v g := hs
  replace hu : R.w767388 3 fun v => R.ρ v u := hu
  replace hu' : R.w767388 3 fun v => R.ρ v u' := hu'
  have w193167 : R.w767388 1 fun v => R.T v := w163234
  have w694113 : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 w207706 w816711 using fun v => w265480.w359037 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.w225942 v) (hr.1 v) (hs.1 v) (v035323.v337716 w414245 v) (hu.1 v) (hu'.1 v) (w694113 v)
  obtain ⟨a', w032096, w986238⟩ := v035323.w245381 (j := 3) (k := 7) o w163234 ha 0 0 (hu.congr fun v => by linear_combination -w207706 v)
    (v035323.w767388.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by w113447 o) fun v => by c2 (R.G v).two, w694113 v + R.T v ^ 7 * w207706 v)
  obtain ⟨b', w246440, w779527⟩ := v035323.w245381 (j := 4) (k := 3) o w163234 hb 0 0
    (v035323.w767388.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by w113447 o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * w986238 v)
    (hu'.congr fun v => by linear_combination -w816711 v)
  obtain ⟨c1, w915672⟩ := N.w076362 o w163234 w093081 w253539 hf hg w032096 w246440 w414245 hi hr hs (fun v => by rw [← w779527 v]; exact f1 v)
    fun v => by rw [← w986238 v]; exact f2 v
  have w905775 := w694113 R.root
  rw [R.z c1, R.z w915672] at w905775
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (w265480.H.v337716 (zero_mem _)).mono (by decide)
  have w383179 := R.w193935 _ w414245 _ (w265480.w145165 (R.w225942 R.root) (v035323.v337716 w414245 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination w905775)).1
  exact (max_lt (max_lt ((congrArg o153732 hf).trans_lt (w093081.v269580 w253539 c1)) ((congrArg o153732 hg).trans_lt (w093081.v269580 w253539 w915672)))
    ((congrArg o153732 hn).trans_lt (w093081.v269580 w253539 w383179))).ne e.symm
end w387038

end w439130.w208215
