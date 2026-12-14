import P.M84647

noncomputable section
namespace w439130.w208215
open w439130.w469703

theorem w467136 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (w376869 : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have w469865 : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * w469865 + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * w376869
theorem w984556 {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (w085608 : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
theorem w380327.fin {C : v479324 K t} {μ π a δ s w b c r n Q : w321541 K t} (N : w380327 C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, w915899 k → w915899 k' → w915899 m → m ≠ 0 → o153732 (T * C.x' - C.x * C.t' - k * C.x * T) ≤ o153732 (μ * m) →
      o153732 (C.z' - k' * C.z) ≤ o153732 (μ * m) → ∃ j, w915899 j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 m) :
    o153732 ((π ^ 2) ^ 16) = 1 / 2 ∧ o153732 (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', w915899 k ∧ w915899 k' ∧ o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ o153732 ((π ^ 2) ^ 28)) ∧
    (∃ j, w915899 j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 ((π ^ 2) ^ 24)) ∧ ∃ k k', w915899 k ∧ w915899 k' ∧ o153732 (k - 1) < 1 ∧
      o153732 (k' ^ 4 - 2) < 1 / 2 ∧ o153732 (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ o153732 ((π ^ 2) ^ 8) := by
  have := N.w283166; have := N.w364621; have := N.cc; have := N.w246440
  have w125023 := N.w125023
  have w162877 := N.w162877
  have w310890 := N.tow536022.w310890
  have w425015 := N.tow536022.w425015
  have hφ : o153732 (π ^ 2) < 1 := (congrArg o153732 (pow_two π)).trans_lt ((w597236 _ _).trans_lt N.hπ)
  obtain ⟨w575353, h0⟩ := w247274 μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, w391106, hj⟩ : ∃ j, w915899 j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 (μ ^ 7) := by
    obtain ⟨w747348, w583709⟩ := N.both (m := μ * μ ^ 7) w915899.v665726 w915899.v665726 w915899.v665726 (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact w597236 _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 w310890) w747348 w583709
  obtain ⟨e, k, l, g, L, ce, w292559, cl, hg, hL, w747348, w583709, w462446⟩ :=
    N.v044035 w391106 (hj.trans ((congrArg o153732 (by ring)).trans_le (w597236 (μ ^ 2) (μ ^ 5))))
  have ne : o153732 e ^ 2 = o153732 μ := by
    rw [← w627039, ← w534527 μ]
    refine w369974 ?_
    rw [sub_neg_eq_add, w534527]
    refine (w583709.trans hL).trans_lt (max_lt ((congrArg o153732 (pow_two μ)).trans_lt (w125023.v269580 w310890 N.hμ)) ?_)
    exact (congrArg o153732 (by ring)).trans_lt (w125023.v269580 w310890 ((w597236 _ (π ^ 2)).trans_lt hφ))
  have w160708 : o153732 e = o153732 (π ^ 2) := by
    have a1 : o153732 (μ * π ^ 2) = o153732 e ^ 2 * o153732 (π ^ 2) := by rw [w125023.w922447, ne]
    refine w984556 (x := o153732 (μ * π ^ 2 + e ^ 3)) (w949011 fun z => (w949011 w310890).ne' (by rw [← ne, z, w652520]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (w949011 w425015) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← w627039, ← w627039, ← (w162877.pow 2).w922447]; exact w462446.trans hL
    · rw [← a1] at z ⊢
      exact w369974 (by rwa [add_sub_cancel_left, w627039])
    · rw [← a1, ← w627039] at z
      rw [← w627039]; exact w369974 (by rwa [add_sub_cancel_right])
  have nm : o153732 μ = o153732 ((π ^ 2) ^ 2) := by rw [← ne, w160708, w627039 (π ^ 2)]
  have w382937 : max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ)) ≤ o153732 (((π ^ 2) ^ 2) ^ 2) := by
    rw [(w162877.pow 2).w922447, w627039 μ, w627039 ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans w382937
  obtain ⟨η, rfl, w855561, -⟩ := w162877.v375454 w160708.le
  replace w855561 := w855561 ce
  have w987726 : o153732 η = 1 := by
    rw [w162877.w922447] at w160708; exact mul_left_cancel₀ (w949011 w425015).ne' (w160708.trans (mul_one _).symm)
  obtain ⟨u, rfl, w144888, -⟩ := (w162877.pow 2).v375454 nm.le
  replace w144888 := w144888 w125023
  obtain ⟨G, rfl, -⟩ := (w162877.pow 2).v375454 (w349968 two_ne_zero (w747348.trans hL))
  obtain ⟨m, rfl, -⟩ := (w162877.pow 2).v375454 (w349968 two_ne_zero (N.hn.trans w382937))
  obtain ⟨i, h4, -⟩ := ((w162877.pow 2).pow 2).v375454 (w583709.trans hL)
  obtain ⟨x, hx, -⟩ := ((w162877.pow 2).pow 2).v375454 (w462446.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 w425015) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 w425015) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := w162877.v375454 (g := η - 1) (by
    have := w597236 (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (w855561.pow 2).w922447, w627039 η, w987726,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have w484899 : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have w755921 : ∀ {y z : w321541 K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → o153732 y < 1 / 2 := fun a1 a2 =>
    ((congrArg o153732 a1).trans_lt ((w915899.v284890 2).v269580 C.w185156 ((R.ker _).2 a2))).trans_eq C.w570428
  obtain ⟨w456038, w475049, c1, w895170, hβ⟩ : ∃ w456038 w475049, w915899 w456038 ∧ w915899 w475049 ∧ o153732 (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * w456038 * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * w475049)) ≤ o153732 ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := w661383 ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (w162877.pow 12).v375454 (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg o153732 (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (w597236 _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * w575353)))
  have w743370 : o153732 u = 1 := le_antisymm (w240676 _) (le_of_not_gt fun z => one_ne_zero ((w484899 R.root).symm.trans (R.z z _)))
  refine ⟨?_, w755921 (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (w125023.pow 8).mul c1, w915899.v122109.add ((w125023.pow 8).mul w895170), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.w570428, show (2 : w321541 K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (w144888.pow 4).w922447, w627039 u, w743370,
      one_pow, one_mul]
  · rw [map_sub, map_pow, w484899, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (w162877.pow 28).v375454 hβ
    obtain ⟨V, hV, -⟩ := (w125023.pow 7).v375454 hj
    obtain ⟨w747348, w583709⟩ := N.both (m := (π ^ 2) ^ 28) ((w125023.pow 8).mul c1) ((w125023.pow 8).mul w895170) w391106
      ((congrArg o153732 (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (w456038 * T ^ 8 + w475049) * hV)).trans_le
        (w597236 _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (w456038 * T ^ 8 + w475049) * V)))
    have e : o153732 ((π ^ 2) ^ 28) = o153732 ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, w144888.w922447, w743370, one_mul]
    obtain ⟨j', w012244, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 w425015) (w747348.trans e.le) (w583709.trans e.le)
    exact ⟨j', w012244, hj'.trans ((congrArg o153732 (by ring)).trans_le (w597236 ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (w597236 _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact w755921 (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, w484899, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := w661383 ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have w560602 := congrArg ψ N.ha
    have w531508 := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 w560602 w531508 ⊢
    exact w467136 (by rw [a0, g1, mul_zero]) a1 a2 a3 w560602 w531508 g1

end w439130.w208215
