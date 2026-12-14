import P.M22802
import P.M64882
import P.M93981

section

noncomputable section

namespace w403962.w525494

open NumberField Module
open w357961.w560388.w574028 (ex)

variable {F : Type} [Field F] [NumberField F]

private def w717789 (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((w859182 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * w439130.v896959.w627752 F

private theorem w192321 (r : ℕ) :
    (w316249 (finrank ℚ F) r : ℝ) * w439130.v896959.w627752 F = 100 * w717789 F r := by
  have h : (w316249 (finrank ℚ F) r : ℝ) =
      100 * ((w859182 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [w316249]
    push_cast
    ring
  rw [w717789, h, mul_assoc]

private theorem w605011 : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem w302794 {r : ℕ} (hr : 2 ≤ r) :
    w439130.v896959.w627752 F ≤ w717789 F r ∧ finrank ℚ F * w439130.v896959.w627752 F ≤ w717789 F r ∧
      r * w439130.v896959.w627752 F ≤ w717789 F r ∧
      r * finrank ℚ F * w439130.v896959.w627752 F ≤ w717789 F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * w439130.v896959.w627752 F ≤ w717789 F r ∧
      (r : ℝ) ^ 4 * w439130.v896959.w627752 F ≤ w717789 F r ∧
      w859182 (finrank ℚ F) * w439130.v896959.w627752 F ≤ w717789 F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have w807921 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right w807921 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans w807921)
  have key : ∀ c : ℝ, c ≤ (w859182 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * w439130.v896959.w627752 F ≤ w717789 F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [w604207 F])
  have w951282 := key 1 (by linarith)
  rw [one_mul] at w951282
  refine ⟨w951282, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem w503898 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem w583419 (n : ℤ) (y : 𝓞 F) :
    w439130.v896959.w168457 ((n : 𝓞 F) * y) ≤ w439130.v023688 n + w439130.v896959.w168457 y := by
  have := w137327 (n : 𝓞 F) y
  rwa [w337652] at this

private theorem w911359 {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : w333144 r u n y) :
    w439130.v896959.w168457 (∏ j, u j ^ ex r j) ≤ w439130.v896959.w168457 y + (r : ℝ) ^ 4 * w439130.v896959.w627752 F ∧
      w439130.v896959.w168457 (∏ j, u j ^ (ex r j - 1)) ≤ w439130.v896959.w168457 y + (r : ℝ) ^ 4 * w439130.v896959.w627752 F ∧
      ∀ j, w439130.v896959.w168457 (u j) ≤ w439130.v896959.w168457 y + (r : ℝ) ^ 4 * w439130.v896959.w627752 F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using w503898 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem w659535 {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : w788144 r ζ α s y) (hy : y ≠ 0) :
    w439130.v896959.w168457 (y * ζ ^ r) ≤ w439130.v896959.w168457 y + r * w439130.v896959.w627752 F := by
  have : w370835 y / finrank ℚ F ≤ w439130.v896959.w168457 y := by
    rw [div_le_iff₀ (by linarith [w605011 (F := F)]), mul_comm]
    exact (w408138 y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section w673210

variable {r : ℕ} {X : F} {R : w703012 F r}

private theorem w583594 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 R.a ≤ w351061.ht X + 6 * w717789 F r ∧
      w439130.v896959.w168457 (R.c - R.a) ≤ w351061.ht X + 6 * w717789 F r ∧
      w439130.v896959.w168457 R.c ≤ w351061.ht X + 6 * w717789 F r := by
  obtain ⟨w951282, w578538, -⟩ := w302794 (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * w439130.v896959.w627752 F :=
    le_mul_of_one_le_right (by positivity) (w604207 F)
  have := w604207 F
  exact ⟨by linarith [hR.w925231], by linarith [hR.w128421], by linarith [hR.w910061]⟩

private theorem w076595 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v023688 (R.w537118 ^ r) ≤ w717789 F r ∧ w439130.v023688 (R.w582664 ^ r) ≤ w717789 F r ∧
      w439130.v023688 R.w173738 ≤ w717789 F r ∧ w439130.v023688 R.nb ≤ w717789 F r ∧
      w439130.v023688 R.w597550 ≤ w717789 F r ∧ w439130.v023688 R.M₀ ≤ 2 * w717789 F r := by
  obtain ⟨-, w578538, -, w104413, w058601, -, w593859⟩ := w302794 (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, w718680, w140021⟩ := R.hn
  have w462571 (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * w439130.v896959.w627752 F) :
      w439130.v023688 (s ^ r) ≤ w717789 F r := by
    have := w275051 s r
    rw [w269138 _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w439130.v896959.w627752 F) :
      w439130.v023688 s ≤ w717789 F r := by
    rw [w269138 _ hs]
    linarith
  refine ⟨w462571 _ hsa hR.w507729.1, w462571 _ w718680 hR.w527512.1, hint _ hna hR.w537118.1, hint _ hnb hR.w582664.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [w269138 _ w140021]
  linarith [hR.w859674, hR.gcd]

private theorem w937732 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v023688 R.w341417 ≤ 5 * w717789 F r ∧ w439130.v023688 R.v563462 ≤ 7 * w717789 F r := by
  obtain ⟨w103335, w549602, w085164, w051830, w070958, w214837⟩ := w076595 hr hR
  have h : w439130.v023688 R.w341417 ≤ 5 * w717789 F r := by
    unfold w703012.w341417
    linarith [w939210 (R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb) R.w597550,
      w939210 (R.w537118 ^ r * R.w582664 ^ r * R.w173738) R.nb, w939210 (R.w537118 ^ r * R.w582664 ^ r) R.w173738,
      w939210 (R.w537118 ^ r) (R.w582664 ^ r)]
  refine ⟨h, ?_⟩
  unfold w703012.v563462
  linarith [w939210 R.M₀ R.w341417]

private theorem w530072 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v599770) ≤ w351061.ht X / r + 4 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v641011) ≤ w351061.ht X / r + 4 * w717789 F r := by
  obtain ⟨hla, hlb, -⟩ := w583594 hr hR
  obtain ⟨w951282, w578538, -⟩ := w302794 (F := F) hr
  have w367731 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ w717789 F r := by linarith [w604207 F]
  have w157548 (y : 𝓞 F) (hy : w439130.v896959.w168457 y ≤ w351061.ht X + 6 * w717789 F r) :
      w439130.v896959.w168457 y / r ≤ w351061.ht X / r + 3 * w717789 F r := by
    have h2 : 6 * w717789 F r / r ≤ 3 * w717789 F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left w367731 hT]
    calc w439130.v896959.w168457 y / r ≤ (w351061.ht X + 6 * w717789 F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = w351061.ht X / r + 6 * w717789 F r / r := add_div _ _ _
      _ ≤ w351061.ht X / r + 3 * w717789 F r := add_le_add_right h2 _
  constructor
  · calc w439130.v896959.w168457 R.α ≤ w439130.v896959.w168457 R.a / r + finrank ℚ F * w439130.v896959.w627752 F := hR.w507729.2.2
      _ ≤ w351061.ht X / r + 3 * w717789 F r + w717789 F r := add_le_add (w157548 _ hla) w578538
      _ = w351061.ht X / r + 4 * w717789 F r := by ring
  · calc w439130.v896959.w168457 R.β ≤ w439130.v896959.w168457 (R.c - R.a) / r + finrank ℚ F * w439130.v896959.w627752 F := hR.w527512.2.2
      _ ≤ w351061.ht X / r + 3 * w717789 F r + w717789 F r := add_le_add (w157548 _ hlb) w578538
      _ = w351061.ht X / r + 4 * w717789 F r := by ring

private theorem w697492 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 (R.a * R.ζ ^ r) ≤ w351061.ht X + 7 * w717789 F r ∧
      w439130.v896959.w168457 ((R.c - R.a) * R.ξ ^ r) ≤ w351061.ht X + 7 * w717789 F r := by
  obtain ⟨hla, hlb, -⟩ := w583594 hr hR
  obtain ⟨-, -, w380324, -⟩ := w302794 (F := F) hr
  exact ⟨by linarith [w659535 hR.w507729 hR.ha],
    by linarith [w659535 hR.w527512 hR.hb]⟩

private theorem w787468 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v604374) ≤ w351061.ht X + 18 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.w277002) ≤ w351061.ht X + 18 * w717789 F r := by
  obtain ⟨w103335, w549602, w085164, w051830, w070958, -⟩ := w076595 hr hR
  obtain ⟨-, w612032⟩ := w937732 hr hR
  obtain ⟨w231511, w990943⟩ := w697492 hr hR
  constructor
  · have e : w153449 R w439130.v896959.v574918.v604374 =
        ((R.v563462 * (R.w582664 ^ r * R.nb * R.w597550 * R.w173738) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.v563462 : 𝓞 F) * R.w498055 * R.w788553 = _
      unfold w703012.w788553 w703012.w498055
      push_cast
      linear_combination (-((R.v563462 : 𝓞 F) * R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550)) * R.w986238
    rw [e]
    linarith [w583419 (R.v563462 * (R.w582664 ^ r * R.nb * R.w597550 * R.w173738)) (R.a * R.ζ ^ r),
      w939210 R.v563462 (R.w582664 ^ r * R.nb * R.w597550 * R.w173738),
      w939210 (R.w582664 ^ r * R.nb * R.w597550) R.w173738,
      w939210 (R.w582664 ^ r * R.nb) R.w597550, w939210 (R.w582664 ^ r) R.nb]
  · have e : w153449 R w439130.v896959.v574918.w277002 =
        ((R.v563462 * (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.v563462 : 𝓞 F) * R.w131230 * R.w868477 = _
      unfold w703012.w868477 w703012.w131230
      push_cast
      linear_combination (-((R.v563462 : 𝓞 F) * R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550)) * R.w779527
    rw [e]
    linarith [w583419 (R.v563462 * (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      w939210 R.v563462 (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb),
      w939210 (R.w537118 ^ r * R.w173738 * R.w597550) R.nb,
      w939210 (R.w537118 ^ r * R.w173738) R.w597550, w939210 (R.w537118 ^ r) R.w173738]

private theorem w259758 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.a) ≤ w351061.ht X + 18 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.b) ≤ w351061.ht X + 18 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.c) ≤ w351061.ht X + 18 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.m) ≤ 14 * w717789 F r := by
  obtain ⟨hla, hlb, hlc⟩ := w583594 hr hR
  obtain ⟨w115776, w612032⟩ := w937732 hr hR
  have h (y : 𝓞 F) (hy : w439130.v896959.w168457 y ≤ w351061.ht X + 6 * w717789 F r) :
      w439130.v896959.w168457 ((R.v563462 : 𝓞 F) * (R.w341417 : 𝓞 F) * y) ≤
        w351061.ht X + 18 * w717789 F r := by
    rw [← Int.cast_mul]
    linarith [w583419 (R.v563462 * R.w341417) y, w939210 R.v563462 R.w341417]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change w439130.v896959.w168457 ((R.v563462 : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, w337652]
  have := w275051 R.v563462 2
  norm_num at this
  linarith

private theorem w554547 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 R.w788553 ≤ finrank ℚ F * w351061.ht X + 11 * (finrank ℚ F * w717789 F r) ∧
      w439130.v896959.w168457 R.w868477 ≤ finrank ℚ F * w351061.ht X + 11 * (finrank ℚ F * w717789 F r) ∧
      w439130.v896959.w168457 R.w615952 ≤ finrank ℚ F * w351061.ht X + 12 * (finrank ℚ F * w717789 F r) := by
  obtain ⟨w951282, -, -, -, -, w197979, -⟩ := w302794 (F := F) hr
  obtain ⟨w103335, w549602, w085164, w051830, w070958, -⟩ := w076595 hr hR
  obtain ⟨hla, hlb, hlc⟩ := w583594 hr hR
  obtain ⟨w231511, w990943⟩ := w697492 hr hR
  obtain ⟨hU, -⟩ := w911359 hr hR.w537118
  obtain ⟨hV, -⟩ := w911359 hr hR.w582664
  obtain ⟨hW, -⟩ := w911359 hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := w605011 (F := F)
  have w110546 : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have w958299 : w717789 F r ≤ finrank ℚ F * w717789 F r :=
    le_mul_of_one_le_left (by linarith [w604207 F]) hd
  have w416294 : ∏ j, R.w026888 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.w986238 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.w779527 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have w547309 : ∏ j, R.w916319 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.w382967 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : w439130.v896959.w168457 (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * w351061.ht X + 8 * (finrank ℚ F * w717789 F r) := by
    have := w196034 (R.ζ ^ r * R.a₂) _ w416294
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.w026888 j ^ ex r j = (R.w173738 : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.w986238] at this
    linarith [w583419 R.w173738 (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ w351061.ht X + 7 * w717789 F r)) w110546]
  have lb₂ : w439130.v896959.w168457 (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * w351061.ht X + 8 * (finrank ℚ F * w717789 F r) := by
    have := w196034 (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.w779527] at this
    linarith [w583419 R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ w351061.ht X + 7 * w717789 F r)) w110546]
  have w615439 : w439130.v896959.w168457 R.c₂ ≤ finrank ℚ F * w351061.ht X + 8 * (finrank ℚ F * w717789 F r) := by
    have := w196034 R.c₂ _ w547309
    rw [show R.c₂ * ∏ j, R.w916319 j ^ ex r j = (R.w597550 : 𝓞 F) * R.c by rw [R.w382967, mul_comm]] at this
    linarith [w583419 R.w597550 R.c, w604207 F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ w351061.ht X + 7 * w717789 F r)) w110546]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.w788553 = ((R.w582664 ^ r * R.nb * R.w597550 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold w703012.w788553; push_cast; ring]
    linarith [w583419 (R.w582664 ^ r * R.nb * R.w597550) (R.ζ ^ r * R.a₂),
      w939210 (R.w582664 ^ r * R.nb) R.w597550, w939210 (R.w582664 ^ r) R.nb]
  · rw [show R.w868477 = ((R.w537118 ^ r * R.w173738 * R.w597550 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold w703012.w868477; push_cast; ring]
    linarith [w583419 (R.w537118 ^ r * R.w173738 * R.w597550) (R.ξ ^ r * R.b₂),
      w939210 (R.w537118 ^ r * R.w173738) R.w597550, w939210 (R.w537118 ^ r) R.w173738]
  · rw [show R.w615952 = ((R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold w703012.w615952; push_cast; ring]
    linarith [w583419 (R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb) R.c₂,
      w939210 (R.w537118 ^ r * R.w582664 ^ r * R.w173738) R.nb, w939210 (R.w537118 ^ r * R.w582664 ^ r) R.w173738,
      w939210 (R.w537118 ^ r) (R.w582664 ^ r)]

private theorem w390789 (hr : 2 ≤ r) (hR : R.v798222 X) :
    w439130.v896959.w168457 R.t₀ ≤ 2 * (finrank ℚ F * w351061.ht X) + 11 * (finrank ℚ F * w717789 F r) ∧
      w439130.v896959.w168457 (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * w351061.ht X) + 12 * (finrank ℚ F * w717789 F r) := by
  obtain ⟨w951282, w578538, -, -, -, -, w593859⟩ := w302794 (F := F) hr
  obtain ⟨-, -, -, -, -, w214837⟩ := w076595 hr hR
  obtain ⟨hla, -, hlc⟩ := w583594 hr hR
  have hd := w605011 (F := F)
  have w958299 : w717789 F r ≤ finrank ℚ F * w717789 F r :=
    le_mul_of_one_le_left (by linarith [w604207 F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.w910061 (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (w661367 R.c)
  have ls₀ : w439130.v896959.w168457 R.s₀ ≤ finrank ℚ F * w351061.ht X + 2 * (finrank ℚ F * w717789 F r) := by
    linarith [hR.w163472]
  have w882928 : w439130.v896959.w168457 R.t₀ ≤
      2 * (finrank ℚ F * w351061.ht X) + 11 * (finrank ℚ F * w717789 F r) := by
    have := w196034 R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.w717726] at this
    have hsum := w608365 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [w337652, w223511] at hsum
    linarith [max_le_add_of_nonneg (w893217 R.M₀) (w661367 (R.s₀ * R.a)),
      w137327 R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      w604207 F]
  have hmax : max (w439130.v896959.w168457 R.s₀) (w439130.v896959.w168457 R.t₀) ≤
      2 * (finrank ℚ F * w351061.ht X) + 11 * (finrank ℚ F * w717789 F r) :=
    max_le (by linarith [w604207 F]) w882928
  exact ⟨w882928, by linarith [w608365 R.s₀ R.t₀, w604207 F]⟩

private theorem w057307 (hr : 2 ≤ r) (hR : R.v798222 X)
    (w619423 : 100 * w717789 F r ≤ w351061.ht X) (x : w439130.v896959.v574918 r) :
    w439130.v896959.w168457 (w153449 R x) ≤ 10 * finrank ℚ F * w351061.ht X := by
  obtain ⟨w951282, -, -, -, -, w197979, -⟩ := w302794 (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := w583594 hr hR
  obtain ⟨w331111, w400725⟩ := w787468 hr hR
  obtain ⟨la, lb, lc, lm⟩ := w259758 hr hR
  obtain ⟨la₁, lb₁, w112869⟩ := w554547 hr hR
  obtain ⟨w882928, w566256⟩ := w390789 hr hR
  obtain ⟨-, ga, w026888⟩ := w911359 hr hR.w537118
  obtain ⟨-, gb, ub⟩ := w911359 hr hR.w582664
  obtain ⟨-, gc, w916319⟩ := w911359 hr hR.sc
  have hd := w605011 (F := F)
  have hL := w604207 F
  have hT : 0 ≤ w717789 F r := by linarith
  have hH : 0 ≤ w351061.ht X := by linarith
  have w958299 : w717789 F r ≤ finrank ℚ F * w717789 F r := le_mul_of_one_le_left hT hd
  have w702439 : w351061.ht X ≤ finrank ℚ F * w351061.ht X := le_mul_of_one_le_left hH hd
  have w863296 : 100 * (finrank ℚ F * w717789 F r) ≤ finrank ℚ F * w351061.ht X := by
    linarith [mul_le_mul_of_nonneg_left w619423 (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, w977926⟩ : w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v599770) ≤ w351061.ht X + 4 * w717789 F r ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v641011) ≤ w351061.ht X + 4 * w717789 F r := by
    have w091241 : w351061.ht X / r ≤ w351061.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, w977926⟩ := w530072 hr hR
    exact ⟨lα.trans (add_le_add_left w091241 _), w977926.trans (add_le_add_left w091241 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact w977926.trans (by linarith)
    · exact w331111.trans (by linarith)
    · exact w400725.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact w882928.trans (by linarith)
    · exact w566256.trans (by linarith)
    · change w439130.v896959.w168457 R.w793836 ≤ _
      unfold w703012.w793836
      linarith [w137327 ((∏ j, R.w026888 j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.w916319 j ^ (ex r j - 1)),
        w137327 (∏ j, R.w026888 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change w439130.v896959.w168457 (R.t₀ * R.w868477 * R.w615952) ≤ _
      linarith [w137327 (R.t₀ * R.w868477) R.w615952, w137327 R.t₀ R.w868477]
    · change w439130.v896959.w168457 ((R.s₀ + R.t₀) * R.w788553 * R.w615952) ≤ _
      linarith [w137327 ((R.s₀ + R.t₀) * R.w788553) R.w615952,
        w137327 (R.s₀ + R.t₀) R.w788553]
    · change w439130.v896959.w168457 (R.t₀ * R.w868477 * R.w788553 -
        (R.s₀ + R.t₀) * R.w788553 * R.w868477) ≤ _
      have hsub := w608365 (R.t₀ * R.w868477 * R.w788553)
        (-((R.s₀ + R.t₀) * R.w788553 * R.w868477))
      rw [w223511, ← sub_eq_add_neg] at hsub
      have hmax : max (w439130.v896959.w168457 (R.t₀ * R.w868477 * R.w788553))
          (w439130.v896959.w168457 ((R.s₀ + R.t₀) * R.w788553 * R.w868477)) ≤
          4 * (finrank ℚ F * w351061.ht X) + 34 * (finrank ℚ F * w717789 F r) :=
        max_le
          (by linarith [w137327 (R.t₀ * R.w868477) R.w788553, w137327 R.t₀ R.w868477])
          (by linarith [w137327 ((R.s₀ + R.t₀) * R.w788553) R.w868477,
            w137327 (R.s₀ + R.t₀) R.w788553])
      linarith
  · fin_cases v
    · exact (w026888 j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (w916319 j).trans (by linarith)

end w673210

theorem w357535 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : w703012 F r) (hR : R.v798222 X)
    (w619423 : (w316249 (finrank ℚ F) r : ℝ) * w439130.v896959.w627752 F ≤ w351061.ht X) :
    (∀ x, w439130.v896959.w168457 (w153449 R x) ≤ 10 * finrank ℚ F * w351061.ht X) ∧
      (∀ x ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.a, w439130.v896959.v574918.b, w439130.v896959.v574918.c} :
          Set (w439130.v896959.v574918 r)),
        w439130.v896959.w168457 (w153449 R x) ≤ w351061.ht X + w316249 (finrank ℚ F) r * w439130.v896959.w627752 F) ∧
      (w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v599770) ≤
          w351061.ht X / r + w316249 (finrank ℚ F) r * w439130.v896959.w627752 F ∧
        w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v641011) ≤
          w351061.ht X / r + w316249 (finrank ℚ F) r * w439130.v896959.w627752 F) ∧
      w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.m) ≤ w316249 (finrank ℚ F) r * w439130.v896959.w627752 F := by
  rw [w192321] at w619423 ⊢
  obtain ⟨w331111, w400725⟩ := w787468 hr hR
  obtain ⟨la, lb, lc, lm⟩ := w259758 hr hR
  have hT : 0 ≤ w717789 F r := by
    linarith [(w302794 (F := F) hr).1, w604207 F]
  refine ⟨w057307 hr hR w619423, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * w717789 F r ≤ 100 * w717789 F r := by linarith
    obtain ⟨lα, w977926⟩ := w530072 hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), w977926.trans (add_le_add_right h4 _)⟩

end w403962.w525494
