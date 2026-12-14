import P.M16281

noncomputable section
namespace w439130.w208215
open w439130.w469703

theorem w864222 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (w731638 : y ^ 2 * k = 0)
    (w969539 : y ^ 2 * l = 0) (w120277 : y ^ 2 * h = 0) (w393090 : y ^ 2 * y = 0) (w002667 : m * y = 0) (w817409 : m ^ 2 = 0) (w029795 : m * n = 0)
    (w762454 : n ^ 2 = 0) (w154881 : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have w105579 : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have w862949 : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * w105579 +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + w762454)
  have w886459 : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * w731638 + w969539 + G * w393090) +
      G * w002667 + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + w120277)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * w105579 + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * w029795
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * w862949 + m * (1 + t) ^ 4 * w886459 + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * w154881 + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * w817409 +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * w002667
  have w966260 : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * w817409
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * w966260 + (a * (1 + t) + p ^ 2 * d) * hC + t * w862949 + t * (1 + t) ^ 4 * w886459 +
    p ^ 4 * t ^ 5 * w105579 + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ} {t s : κ} (ht : t ∉ G.C) (w410163 : s ^ 2 = t)
include ht w410163
theorem w846178 {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, w410163])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem w640088 {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (w108912 ht)), h1⟩
theorem v258391 {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, w694113⟩ := w079641 ht hg hu hu' e2
  rw [w694113] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have w858857 : G.H t 6 z := by rw [hz]; hh
  have h1 := (v193183 (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (w139014 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (w846178 (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht w410163 h1 (by hh) (by linear_combination -z * w410163)).2
  obtain ⟨rfl, -⟩ := w846178 (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht w410163 hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * w410163)
  obtain ⟨c, hc, w033666, w574061⟩ := v957874 ht ha hb hi hj hi (w166225 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [w694113, w033666, w574061]; c2 two, two, by rw [w033666]⟩
omit ht w410163 in
theorem w104544 (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end w265480

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
theorem w661383 (c : w321541 K t) : ∃ (B : Type) (_ : CommRing B) (φ : w321541 K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → o153732 g ≤ o153732 c :=
  ⟨w321541 K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact w597236 _ _⟩
theorem w003788 {f g : w321541 K t} (h : o153732 (f ^ 2) < o153732 (g ^ 2)) : o153732 f < o153732 g := by
  rw [w627039, w627039] at h; exact lt_of_pow_lt_pow_left₀ 2 (w267802 _) h
theorem w349968 {f g : w321541 K t} {n : ℕ} (hn : n ≠ 0) (h : o153732 (f ^ n) ≤ o153732 (g ^ n)) : o153732 f ≤ o153732 g := by
  rw [w627039, w627039] at h; exact le_of_pow_le_pow_left₀ hn (w267802 _) h
theorem w187819 {f g c : w321541 K t} (a : o153732 f < o153732 c) (b : o153732 g ≤ o153732 c) : o153732 (f * g) < o153732 (c ^ 2) := by
  rw [w627039, pow_two]
  exact (w922447 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (w267802 _) ((w267802 _).trans_lt a))
theorem w915899.up {c f g : w321541 K t} (h : w915899 c) (h0 : c ≠ 0) (a : o153732 f < o153732 g) : o153732 (c * f) < o153732 (c * g) := by
  rw [h.w922447, h.w922447]; exact mul_lt_mul_of_pos_left a (w949011 h0)
theorem v479324.v270081 [IsAlgClosed K] (C : v479324 K t) {φ : w321541 K t} (h : w915899 φ) : ∃ b, w915899 b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, w093081, hy, h1⟩ : ∃ y, w915899 y ∧ y ^ 2 = φ ^ 2 + 4 ∧ o153732 (φ + y) ≤ o153732 (2 : w321541 K t) := by
    obtain ⟨y, w093081, hy⟩ := (show w915899 (φ ^ 2 + 4) by cn).v485831 two_pos
    by_contra b
    have w747348 : o153732 (2 : w321541 K t) < o153732 (φ + y) := lt_of_not_ge fun z => b ⟨y, w093081, hy, z⟩
    have w583709 : o153732 (2 : w321541 K t) < o153732 (φ + -y) := lt_of_not_ge fun z => b ⟨-y, w093081.v480196, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' w747348 w583709 (w267802 _) (w267802 _)
    rw [← (w915899.v284890 2).w922447, ← (h.add w093081).w922447, ← w534527,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, w246440, -⟩ := (w915899.v284890 2).v375454 h1
  exact ⟨b, w246440 (h.add w093081), mul_left_cancel₀ (pow_ne_zero 2 C.w185156) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end w439130.w208215
