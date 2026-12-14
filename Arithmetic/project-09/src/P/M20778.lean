module

public import P.M03078
public import P.M27731
public import P.M00329
public import P.M80313
import P.M83770
import P.M35160

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086 w372599

private theorem w323933 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : v412880 Λ} (hF : F.w078039) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : w451035 w724855.v233276 S (w595371 (w857491 a T₁) (w857491 β T₂))) :
    F.val (w156992 S id) ≤ a * F.val (w156992 T₁ id) + β * F.val (w156992 T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (v412880.v974137.le' hF ((h₁.1.w857491 _).w595371 (h₂.1.w857491 _)) (w085598 (w825182 h₁.2 _) (w825182 h₂.2 _)) h id).trans
    (F.v904578 ..)

private theorem w562055 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (w651222 → Q) → ℚ} (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : w701048 ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : w919816 ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.w078039)
    (hc₁ : ∀ D : (w651222 → Q) → ℚ, (F.v663963 w301100).val (w156992 (v205952 m D) id) ≤ F.val (w156992 D w339124) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.v663963 w301100).val (w156992 (v386819 (w168261 m) w539099 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (w156992 (L 0) w339124) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := w474459 (L 0)
  have h₁ : Integral (v205952 m D) ∧ v205952 m D ≠ 0 := ⟨w477888 hint, w149805 hm hD0⟩
  have h₂ := And.intro (w727241 (E := w168261 m) (len := w539099) (ρ := Real.log (Fintype.card Q)))
    (w502368 (len := w539099) (ρ := Real.log (Fintype.card Q)) (w252978 hm))
  have hle := w002938 hL w032394 (fun h k hh => w342403 hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have w107972 := w323933 (F := F.v663963 w301100) (v412880.v974137.v663963 hF w301100) h₁ h₂ hle
  have w800715 := w013931 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at w800715
  push_cast at *
  linarith

theorem w296995 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.w078039 → ∀ (D : (w651222 → Q) → ℚ) (Z : (w651222 → Q) → ℤ),
      (∀ z, |(w412903 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (w156992 D w339124) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, w225188⟩ := ((w898315 hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := v733743 hm
  set β := ⌈w919816 ε' m q (ρ + 2) + 1⌉₊
  have w463900 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((w463900.eventually_ge_atTop (Real.log 2 / ε')).and (w463900.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, w776071, hconst⟩ := hq₀ _ hQ
  have w376242 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans w376242) (Nat.le_ceil K)
  have key := w562055 (w869253 w376242 hE hD') (w112956 (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 w776071) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have w750152 : F.val (w156992 (w223371 D Z 0) w339124) = F.val (w156992 D w339124) := F.smul two_ne_zero D w339124
  have w670458 : w919816 ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [w919816, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ w919816 ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (w889903 hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [w750152, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 w225188) hu
  rw [w670458] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end w357961
