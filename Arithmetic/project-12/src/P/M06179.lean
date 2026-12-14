import P.M15062

noncomputable section
namespace w439130.w208215
open w439130.w469703

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t

structure w380327 (C : v479324 K t) (μ π a δ s w b c r n Q : w321541 K t) : Prop extends w536022 C μ (π ^ 2) a δ where
  hμ : o153732 μ < 1
  hπ : o153732 π < 1
  w283166 : w915899 π
  w364621 : w915899 w
  w246440 : w915899 b
  cc : w915899 c
  w648733 : w354531 1 s
  w779923 : w354531 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : o153732 (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : o153732 (n ^ 2) ≤ max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ))

variable {C : v479324 K t} {μ π a δ s w b c r n Q : w321541 K t}
theorem w536022.v762676 (N : w536022 C μ (π ^ 2) a δ) (hμ : o153732 μ < 1) (hπ : o153732 π < 1) (w283166 : w915899 π) (w364621 : w915899 w) (w648733 : w354531 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : o153732 (s ^ 2 - T) < 1) : ∃ b c r n Q, w380327 C μ π a δ s w b c r n Q := by
  have w521924 := N.w521924
  obtain ⟨b, w246440, hb⟩ := C.v270081 N.w162877
  obtain ⟨c, cc, hc⟩ := (show w915899 (1 + π ^ 2 * w) by cn).v485831 two_pos
  obtain ⟨w575353, h0⟩ := N.w098123
  obtain ⟨m, hm, -⟩ := N.w162877.v375454 (w349968 four_ne_zero ((congrArg o153732 (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * w575353) by ring))).trans_le (w597236 _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * w575353 :=
    mul_left_cancel₀ (pow_ne_zero 4 N.w425015) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, w779923⟩ := w283166.v375454 (w349968 two_ne_zero ((congrArg o153732 hz).trans_le (w597236 _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, w283166, w364621, w246440, cc, w648733, w779923 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.w425015 (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := w349968 two_ne_zero ((congrArg o153732 h1).trans_le (w597236 _ _))
  rcases le_total (o153732 m) (o153732 μ) with h | h
  · refine le_max_of_le_left ?_
    rw [w627039, w627039]; exact pow_le_pow_left₀ (w267802 _) (w317951 (w597236 _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [w627039, w627039]; exact pow_le_pow_left₀ (w267802 _) (w317951 ((w597236 _ _).trans h) le_rfl) 2

namespace w380327
variable (N : w380327 C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem w045403 : w354531 2 Q := by
  have := N.w648733; have := N.w779923; have := N.w283166; have := N.w364621; have := N.cc
  rw [N.hQ]; gg
theorem w503105 (L : List (ℕ × w321541 K t)) {l S y₀ y₁ : w321541 K t} (hL : L.Forall fun q => w354531 q.1 q.2) (cl : w915899 l)
    (h1 : o153732 (μ ^ 2) < o153732 l) (g₀ : w354531 3 y₀) (g₁ : w354531 3 y₁) (h : o153732 (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < o153732 l) :
    ∃ R : v035323 K t, R.v753664 L ∧ ∃ y y', R.w767388 3 y ∧ R.w767388 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.w283166; have := N.w246440; have := N.cc; have := C.gp
  have u := fun {f g : w321541 K t} => (N.w162877.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.tow536022.w425015)
  refine N.tow536022.v306299 L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg o153732 (by ring)).trans_lt (u ((w553154 ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) ((w267802 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have w731638 := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 w731638 ⊢
  have two : (2 : B) = 0 := by linear_combination w731638 + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem w845589 {l S y y' : w321541 K t} (cl : w915899 l) (h1 : o153732 (μ ^ 2) < o153732 l) (h2 : o153732 ((π ^ 2) ^ 2 * μ) < o153732 l) (hy : w354531 3 y)
    (hy' : w354531 3 y') (h : o153732 ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < o153732 (l ^ 2)) :
    ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.w283166; have := N.w364621; have := C.gp
  have u := fun {f g : w321541 K t} => (N.w162877.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.tow536022.w425015)
  refine N.tow536022.w202979 (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg o153732 (by ring)).trans_lt (u ((w553154 ((π ^ 2) ^ 4) _).trans_lt (w187819 h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) ((w267802 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (w187819 h1 h1.le))
  have w731638 := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 w731638 ⊢
  have two : (2 : B) = 0 := by linear_combination w731638 + g2
  c2 two, g1
theorem w949345 (R : v035323 K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem w744206 (R : v035323 K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem w460362 (R : v035323 K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.w949345, N.w744206, mul_one, sub_eq_zero] at this
theorem w398963 (R : v035323 K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : o153732 (w + c) < 1 := by
  have z : w354531 3 (0 : w321541 K t) := (w354531.v990159 w915899.v665726).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.w503105 [] (S := Q ^ 4 * C.p) trivial w915899.v122109
    (by rw [w276962, pow_two]; exact (w597236 _ _).trans_lt N.hμ) z z (by simp [w652520, w276962])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := v035323.v337716 (R := R) (N.w364621.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.w460362] at e1
  have := w265480.w166225 (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.w225942 v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.w398963 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (w265480.w108912 (R.w225942 v)))
theorem w600159 (R : v035323 K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.w398963 R v
theorem both {k k' j m : w321541 K t} (w292559 : w915899 k) (w452164 : w915899 k') (w391106 : w915899 j)
    (h : o153732 ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ o153732 m) :
    o153732 (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ o153732 m ∧ o153732 (C.z' - j * k' * C.z) ≤ o153732 m := by
  have := C.w507285; have := C.w858857; have := C.w236694; have := C.w776349
  have h1 := (C.w814908 (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg o153732 (by rw [C.v641011]; ring)).trans_le h)
  rwa [w534527, C.v959090 fun R v => by rw [N.w744206]; exact one_ne_zero,
    C.v959090 fun R v => by rw [N.w949345]; exact w265480.w108912 (R.w225942 v), max_le_iff] at h1
end w380327

end w439130.w208215
