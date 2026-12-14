import P.M16281

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w586249 {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := w809898 (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := w670034 v (v * t)
  obtain ⟨w080042, w773159, h3⟩ : ∃ w080042 w773159, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * w080042 + 2 * w773159 :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * w773159 + f ^ 7 * w080042, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * w773159) * h⟩

theorem w265480.v122109 {κ : Type} [Field κ] {G : w265480 κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (w160708 : e * f = 0) (w644468 : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have w694113 : f * d = f * c * (1 + t) := G.v113332 (by linear_combination f ^ 2 * w644468 + f * s * (1 + t) * w160708)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', w033666, w574061⟩ := w265480.v596482 (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, w694113]; ring)
  refine ⟨k, hk, k', hk', w033666, w574061, ?_⟩
  obtain ⟨a, ha, b, hb, w727708⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, w033666⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨w747348, w583709, -⟩ := w265480.v777704 ht hw (add_mem (pow_mem hk 2) hk₀) hw (w265480.w166225
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, w727708] at e2; c2 two, e2))
  exact ⟨by c2 two, w583709, by c2 two, w747348 + m * w583709⟩
theorem w265480.w897242 {κ : Type} [Field κ] {G : w265480 κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
theorem w536022.v122109 {C : v479324 K t} {μ φ a δ n : w321541 K t} (N : w536022 C μ φ a δ) (hφ : o153732 φ < 1) (ha : ¬ o153732 a < 1) (hn : w915899 n)
    (hσ : o153732 (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ o153732 μ < 1 ∨ o153732 n = 1 ∧ o153732 (1 + n) = 1) : o153732 μ < 1 ∧ ∃ v c g s, w915899 v ∧
      w915899 c ∧ w915899 g ∧ o153732 v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ o153732 (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have w125023 := N.w125023
  obtain ⟨v, w321856, -, ho⟩ := C.w089312 (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact w265480.w711489 (R.w225942 v)) ga
  obtain ⟨e, f, s, ce, cf, w648733, w986238, rfl, hf⟩ : ∃ e f s, w915899 e ∧ w915899 f ∧ w354531 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ o153732 f < 1 ∧ ¬ o153732 s < 1) := by
    rcases le_or_gt (o153732 (a - v * (1 + T))) (o153732 φ) with b | b
    · obtain ⟨s, w410163, -, w648733⟩ := N.w162877.v375454 b
      exact ⟨φ, 1, s, N.w162877, w915899.v122109, w648733 1 (by gg), w410163, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := w407853 (a - v * (1 + T))
      obtain ⟨s, w410163, -, w648733⟩ := ce.v375454 he.ge
      obtain ⟨f, w160708, cf, -⟩ := ce.v375454 (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.w162877, w648733 1 (by gg), w410163, w160708, Or.inr ⟨ce.w815567 (((congrArg o153732 w160708.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.v269580 (w731569 (((w267802 _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg o153732 w410163.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.w425015
  have w942729 : ∀ (k : ℕ) (x w : w321541 K t), x = e ^ k * (e * f * w) → o153732 x < o153732 (e ^ k) := fun k x w hx =>
    (congrArg o153732 hx).trans_lt ((ce.pow k).v269580 (pow_ne_zero k e0) ((w597236 _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := w321856.v485831 two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination w986238
  obtain ⟨w, hw⟩ := w586249 μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', w884060, w093565, e2⟩ := N.w202979 (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (w942729 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (w942729 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, w163234, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.v306299 [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨w648733, w884060, w093565⟩ (ce.pow 4) (w942729 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := v142819 (K := K) (t := t) (w949011 (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (w942729 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.w098123
  have w450000 : w915899 (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have w160708 := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have w410163 : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have f670928 : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [w160708 v, zero_mul, add_zero, w410163 v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' w033666 w574061 w727708 w586233 using fun v => w265480.v122109 (d := R.ρ v δ) (R.w225942 v) (v035323.v337716 cf v) (v035323.v337716 cc v) (v035323.v337716 hn v)
    (v035323.v337716 w450000 v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (w160708 v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [w160708 v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [w410163 v, f670928 v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, f670928 v] at this
      exact this)
  have key : ∀ j, w915899 j → (∀ v, k v = R.ρ v j) → ∃ g, w915899 g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j w391106 hj => by
    have hs' : R.w767388 1 fun v => R.ρ v s := hs
    have w193167 : R.w767388 1 fun v => R.T v := w163234
    have o' : R.w767388 0 fun _ => 1 := (v035323.w767388.v990159 w915899.v122109).congr fun v => (map_one _).symm
    have hy1 : R.w767388 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := v035323.w064746 (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o w163234 hk' 0 0 (by w113447 o)
      (fun v d b => w265480.w897242 (add_mem (v035323.v337716 hn v) (pow_mem (v035323.v337716 hn v) 2)) d b)
      (v035323.w767388.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by w113447 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, w574061 v)
      (v035323.w767388.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by w113447 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, w033666 v)
    obtain ⟨g', cg', rfl⟩ := cg.v485831 four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have w597550 : o153732 (c ^ 2) = 1 := le_antisymm (w240676 _) (le_of_not_gt fun b =>
      ha (w155057 ((w597236 _ _).trans_lt b) ((w597236 _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have w568829 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).v113332 (by
        rw [← w727708 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) w568829
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), w321856, cc, cg, w597550, by ring, (R.ker _).2 fun v => ?_⟩
      have := w033666 v
      rw [hg v, w568829 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).v113332 (by c2 (R.G v).two, this))
    · exfalso
      have w747348 := R.nz hn h1 R.root
      have w583709 := R.nz (w915899.v122109.add hn) h2 R.root
      have w462446 := R.nz w321856 w597550 R.root
      have w810668 := w410163 R.root
      rw [w160708, zero_mul, add_zero, ← mul_assoc] at w810668
      have w623347 := mul_right_cancel₀ (w265480.w711489 (R.w225942 R.root)) w810668
      have w355749 := w586233 R.root
      rw [← w727708] at w355749
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at w583709 w462446 w355749
      refine mul_ne_zero (pow_ne_zero 4 w462446) (mul_ne_zero (pow_ne_zero 7 w583709) (pow_ne_zero 3 w747348)) ?_
      rw [← mul_pow (R.ρ R.root μ), w623347] at w355749
      c2 (R.G R.root).two, w355749
  · have w568829 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).v113332 (by
      rw [← w727708 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ w915899.v665726 w568829
    refine (hs1 (ho e s g ce e0 w986238 cg ((R.ker _).2 fun v => ?_))).elim
    have := w033666 v
    rw [hg v, w568829 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).v113332 ((R.G v).v113332 (by linear_combination this)))

end w439130.w208215
