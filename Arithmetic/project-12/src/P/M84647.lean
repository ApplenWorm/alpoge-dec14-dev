import P.M06179

noncomputable section
namespace w439130.w208215.w380327
open w439130.w469703

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
variable {C : v479324 K t} {μ π a δ s w b c r n Q : w321541 K t} (N : w380327 C μ π a δ s w b c r n Q)
include N

theorem v044035 {j₀ : w321541 K t} (c₀ : w915899 j₀) (h₀ : o153732 (C.p - j₀ * C.x * C.z) ≤ o153732 (μ ^ 2)) : ∃ e k l g L : w321541 K t,
    w915899 e ∧ w915899 k ∧ w915899 l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ o153732 L ≤ max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ)) ∧
    o153732 (g ^ 2) ≤ o153732 L ∧ o153732 (e ^ 2 + μ) ≤ o153732 L ∧ o153732 (μ * π ^ 2 + e ^ 3) ≤ o153732 L := by
  have := N.w648733; have := N.w779923; have := N.w283166; have := N.w364621; have := N.cc; have := N.w246440; have := N.w125023; have w045403 := N.w045403
  have := N.ga; have := N.w521924; have := C.w507285; have := C.w858857; have := C.gp
  have hμ := N.hμ
  have hE : o153732 (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg o153732 (by ring)).trans_lt (w155057 (w155057 N.hs
    ((w597236 2 T).trans_lt (by rw [C.w570428]; norm_num))) ((w597236 π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, w292559, cl, ne, w183657, w110838, ho⟩ := C.w811379 (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) w045403
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := w265480.w640088 (R.w225942 v) (N.w398963 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.w600159 R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace w183657 := w183657.trans_lt hE
  replace w110838 := w110838.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have w139606 : w354531 2 g := by rw [← hg]; gg
  have w571971 : o153732 g < 1 := hg ▸ w376164 hE (w155057 (w155057 ((w597236 _ _).trans_lt ne) ((w597236 _ _).trans_lt w183657))
    ((w597236 _ _).trans_lt w110838))
  have sp : ∀ {x : w321541 K t} (m : ℕ), o153732 x < 1 → o153732 (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg o153732 (pow_succ _ m)).trans_lt ((w553154 _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := w334567 (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := w334567 (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, w809109, eL⟩ := w334567 L1 L2
  rw [e1, e2] at eL
  have w747348 := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have w583709 := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have w462446 := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have w810668 := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, w292559, cl, hg, le_of_not_gt fun hL => ?_, w747348, w583709, w810668⟩
  have w663594 : o153732 L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 w571971) (w155057 (sp 1 ne) hμ)) (max_lt
    (w155057 (w155057 (w155057 (sp 1 w183657) (sp 1 w110838)) (sp 3 N.small)) ((w597236 _ _).trans_lt hμ))
    (w155057 ((w597236 _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, w093081, rfl⟩ := w809109.v485831 two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, w066881⟩ := max_lt_iff.1 hL
  have p0 := (w267802 _).trans_lt m1
  have w253539 := w731569 p0
  have ny : o153732 y < 1 := (w003788 (g := 1) (by rwa [one_pow, w276962])).trans_eq w276962
  obtain ⟨G, rfl, -, w347869⟩ := w093081.v375454 (w349968 two_ne_zero w747348)
  replace w139606 := w347869 2 w139606
  obtain ⟨i, h4, ci, -⟩ := w809109.v375454 w583709
  obtain ⟨j, h5, w391106, -⟩ := w809109.v375454 w462446
  obtain ⟨x, hx, w040329, -⟩ := w809109.v375454 w810668
  replace ci := ci (by cn)
  replace w391106 := w391106 (by cn)
  replace w040329 := w040329 (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, w354531 3 y₀ ∧ w354531 3 y₁ ∧
      o153732 (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < o153732 (y ^ 2) ∧ o153732 (e ^ 4) < o153732 (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) p0
    have f := fun {z : w321541 K t} (h : o153732 z < 1) => (hψ _).2 (w809109.v269580 w253539 h)
    have g1 := f N.hπ
    have g2 := f ne
    have w731638 := f w183657
    have w969539 := f w110838
    have w120277 := f N.small
    have w393090 := f ny
    have w002667 := (hψ _).2 (w187819 (w003788 m1) le_rfl)
    have w817409 := (hψ _).2 m1
    have w029795 := (hψ _).2 (w187819 (w003788 m1) (w003788 hn).le)
    have w762454 := (hψ _).2 hn
    have w154881 := (hψ _).2 w066881
    have w776349 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have w560602 := congrArg ψ h4
    have w531508 := congrArg ψ h5
    have w142267 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have w955566 := congrArg ψ N.hd
    have w595379 := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 w731638 w969539 w120277 w393090 w002667 w817409 w029795 w762454 w154881 w776349 a0 a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * w817409
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * w560602 + ψ e * ψ i * g2 - ψ y * ψ i * w002667 + w817409⟩
    linear_combination ψ j₀ * w864222 two a1 a2 a3 w560602 w531508 w142267 a7 w955566 rfl w595379 g1 w731638 w969539 w120277 w393090 w002667 w817409 w029795 w762454 w154881 + ψ Q ^ 4 * w776349
  obtain ⟨u, u', w884060, w093565, e2⟩ := N.w845589 (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) w809109 m1 w066881 (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) (w949011 (pow_ne_zero 2 w253539))
      have g1 := (hψ _).2 (w187819 he (w317951 hW.le (w597236 (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (w187819 m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, w163234, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.w503105 [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.w648733, w139606, w884060, w093565⟩ w809109 m1 g₀ g₁ hW
  choose d hd w694113 w033666 w574061 using fun v => w265480.v258391 (R.w225942 v) (N.w398963 R v) (v035323.v337716 ci v) (v035323.v337716 w391106 v) (v035323.v337716 w040329 v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.w460362, N.w949345, N.w744206] at a1
      rwa [mul_right_cancel₀ (w265480.w108912 (R.w225942 v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.w460362] at this)
  have hG' : R.w767388 2 fun v => R.ρ v G := hG
  have hu1 : R.w767388 3 fun v => R.ρ v u := hu
  have w193167 : R.w767388 1 fun v => R.T v := w163234
  have o' : R.w767388 0 fun _ => 1 := (v035323.w767388.v990159 w915899.v122109).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := v035323.w064746 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o w163234 hd 1 0 (by w113447 o)
    (fun v d b => w265480.w104544 d b)
    (v035323.w767388.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by w113447 o) fun v => by c2 (R.G v).two, w574061 v)
    (v035323.w767388.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by w113447 o)
      fun v => by c2 (R.G v).two, w033666 v)
  obtain ⟨d1, c1, f1⟩ := ci.v485831 two_pos
  obtain ⟨d2, w895170, f2⟩ := cd.v485831 two_pos
  obtain ⟨d3, w915672, w207706⟩ := (cd.add w391106).v485831 two_pos
  have w043592 := ho y G d1 d2 d3 w093081 (left_ne_zero_of_mul (pow_two y ▸ w253539)) hg c1 w895170 w915672 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) w207706
    have w560602 := w033666 v
    rw [hd' v] at w560602
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 w560602 ⊢
    exact sub_eq_zero.2 ((R.G v).v113332 (by
      c2 (R.G v).two, w560602 + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.w600159 R v)))
  have w560602 : R.ρ R.root G ^ 2 = _ := w033666 R.root
  rw [R.z w043592, zero_pow two_ne_zero] at w560602
  obtain ⟨w617143, w020316, w209388⟩ := w265480.w640088 (R.w225942 _) (N.w398963 R _) (v035323.v337716 ci _) (hd _) (add_mem (hd _) (v035323.v337716 w391106 _)) w560602.symm
  rw [w020316, zero_add] at w209388
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact w809109.v269580 w253539 (sp 1 w043592)
  · rw [h4]; exact w809109.v269580 w253539 (R.w193935 _ ci _ w617143)
  · rw [h5]; exact w809109.v269580 w253539 (R.w193935 _ w391106 _ w209388)
  · rw [hx]; exact w809109.v269580 w253539 (R.w193935 _ w040329 _ (w694113 R.root))

end w439130.w208215.w380327
