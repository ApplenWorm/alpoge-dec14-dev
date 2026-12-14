module
public import P.M30483
public import P.M05796
public import P.M70818
public import P.M42796
public import P.M90789
public import P.M04327

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

theorem w178017.w747061 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w530770 (w.v886128.v439092 P n a E) (w.v886128.v439092 P n b E) = Cone.v376252 P n a b :=
  w.v886128.w747061 P h7 ha hb hE

theorem w178017.w514595.w624427 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)
    {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n (sc.τ / 10) E (w.w623945 β X) := by
  have hPs : P ∈ w.w467740 := J.w131364 hP
  obtain ⟨E, hE⟩ := w104564 w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w462571 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hb := J.hat
  have w879496 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans w462571)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem w178017.w625872.w043208 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : w131897 → ZMod ((P : ℕ) ^ n)} {V V' : w131897 → 𝓞 L}
    (h : w.w625872 P n τ E V) (h' : v780494 (fun o => V o ≠ V' o) ≤ τ') : w.w625872 P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.w293067 P n (V' o)} ⊆ {o | E o ≠ w.w293067 P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : v780494 (fun o => E o ≠ w.w293067 P n (V' o)) ≤
      v780494 (fun o => E o ≠ w.w293067 P n (V o)) + v780494 (fun o => V o ≠ V' o) := by
    unfold v780494
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem w816080.w891704 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) (sc : w816080)
    (hc : w.w809109 ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.w809109 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.w126749
  have hG : 100 ≤ sc.G := sc.w487912.trans sc.w935568
  have w736210 : 0 < sc.G := by linarith
  have w437587 := sc.ω.w077387
  have he1 := sc.w424259
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w344235 : w.w809109 ≤ sc.G := hc.trans sc.w935568
  have w382075 : (Fintype.card w.D : ℝ) ≤ sc.G := w.w284840.trans w344235
  have hc0 : 0 ≤ w.w809109 := by linarith [w.w284840]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have w793207 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have w134672 : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have w688451 : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ w736210.le w793207 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have w036682 : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.w659948
  rw [div_le_iff₀ (by positivity)]
  have w643135 : sc.G + sc.G + w.w809109 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.w809109 * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have w660186 : 2 * sc.G * sc.e + 18 * w.w809109 * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right w344235 (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.w809109 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [w643135, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.w809109 * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.w809109 * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul w382075 w660186 hpos w736210.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have w796075 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [w796075, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem w178017.w754733 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) (sc : w816080)
    {x x' : w.W.M.F} (hx : w.v090508 x sc.G sc.G sc.e) (hx' : w.v090508 x' sc.G sc.G sc.e) (hω : w.w231743 sc.ω)
    (hc : w.w809109 ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.w953472 ε fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.w126749
  have he1 := sc.w424259
  have hG : 100 ≤ sc.G := sc.w487912.trans sc.w935568
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.w761885 hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [w816080.w891704 w sc hc])
  have w376869 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [w376869] at key
  linarith

end w883580.Field.v690086
