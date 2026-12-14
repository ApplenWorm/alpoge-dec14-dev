module
public import P.M10757
public import P.M93060
public import P.M22073
public import P.M75561
public import P.M38925
public import P.M78807
public import P.M76341
public import P.M31527

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w261448 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    w327685 (w390207 z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [w100375, w100375, Int.ceil_intCast]
  · rw [w100375]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [w100375]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem w725698 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.v748064 G (w390207 z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, w573381⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • w004295 v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [w004295, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [w004295]
      field_simp
  have w672845 : (w004295 v).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have e : (fun θ => 𝔟.v748064 G (w390207 z θ)) = fun θ => 𝔟.v748064 (w004295 v) (w398523.w390207 θ z) := by
    funext θ
    exact w657597.w649538 w672845 𝔟 hG w573381 _
  rw [e]
  exact w398523.w900739 𝔟 v z

theorem w281633 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w837606 (z : M.F) (θ : ℝ) : Z.w420401 (w390207 z θ) = w390207 (Z.w420401 z) θ := by
  apply w560912.ext
  funext a
  rw [w345391, w100375, w100375, w345391]

theorem w529379 {𝔟 : w657597 M} (h : 𝔟.w015542) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.v748064 (toF g) z ≤ (Z.w692982 𝔟).v748064 (w004295 x) (Z.w420401 z) + Z.v121985 𝔟 x q := by
  have w418463 := w281633 (𝔽 := 𝔽) hg
  have hdx : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hi1 := w725698 𝔟 w418463 z
  have w264240 := w725698 (Z.w692982 𝔟) hdx (Z.w420401 z)
  have w167635 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.v748064 (toF g) (w390207 z θ) ≤
      (Z.w692982 𝔟).v748064 (w004295 x) (w390207 (Z.w420401 z) θ) + Z.v121985 𝔟 x q := by
    intro θ hθ
    have hz := w261448 hlo hhi hθ
    have hz' := Z.w584141 hz
    rw [Z.w837606] at hz'
    have hs := Z.w766306 h hg hgx hz hq
    rw [Z.w837606] at hs
    rw [w657597.w588048 w418463 𝔟 hz, w657597.w588048 hdx (Z.w692982 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (w264240.add intervalIntegrable_const) w167635
  rw [intervalIntegral.integral_add w264240 intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [w657597.w527598 w418463 𝔟 z, w657597.w527598 hdx (Z.w692982 𝔟) (Z.w420401 z)]
  simpa using hmono

theorem w240791 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.v748064 (toF g) z ≤ (Z.w369857 c).v748064 (w004295 x) (Z.w420401 z) + Z.v166931 c x q := by
  have w418463 := w281633 (𝔽 := 𝔽) hg
  have hdx : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).v748064 (toF g) z - if a < 0 then z.v463997 else 0 :=
    w043232.w855786 c (fun 𝔟 => 𝔟.v748064 (toF g) z)
      (by rw [w657597.w058401 w418463, w925553.w510089])
      (by rw [w657597.w058401 w418463, w560912.w259590])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.w369857 c).step a).v748064 (w004295 x) (Z.w420401 z) - if a < 0 then (Z.w420401 z).v463997 else 0 :=
    w043232.w855786 (Z.w369857 c) (fun 𝔟 => 𝔟.v748064 (w004295 x) (Z.w420401 z))
      (by rw [w657597.w058401 hdx, w925553.w510089])
      (by rw [w657597.w058401 hdx, w560912.w259590])
  have hO := Z.w899436 c x q
  have hm : (Z.w420401 z).v463997 = z.v463997 := (Z.w194888 z).1
  have w167635 : ∀ a, ((c.step a).v748064 (toF g) z - if a < 0 then z.v463997 else 0) ≤
      (((Z.w369857 c).step a).v748064 (w004295 x) (Z.w420401 z) - if a < 0 then (Z.w420401 z).v463997 else 0) +
        Z.v121985 (c.step a) x q := by
    intro a
    have hs := Z.w529379 (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.w369857 c).step a = Z.w692982 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.v748064 (toF g) z = ∫ a, ((c.step a).v748064 (toF g) z - if a < 0 then z.v463997 else 0) := rfl
    _ ≤ ∫ a, ((((Z.w369857 c).step a).v748064 (w004295 x) (Z.w420401 z) -
          if a < 0 then (Z.w420401 z).v463997 else 0) + Z.v121985 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) w167635
    _ = (Z.w369857 c).v748064 (w004295 x) (Z.w420401 z) + Z.v166931 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end w507421

end w883580.Field
