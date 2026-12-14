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

private theorem w323933 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : v412880 Λ} (hF : F.w078039)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : w451035 w724855.v233276 S (w595371 (w857491 a T₁) (w857491 β T₂))) :
    F.val (w156992 S id) ≤ a * F.val (w156992 T₁ id) + β * F.val (w156992 T₂ id) := by
  refine (v412880.v974137.le' hF ((h₁.1.w857491 a).w595371 (h₂.1.w857491 β))
    (w085598 (w825182 h₁.2 a) (w825182 h₂.2 β)) h id).trans ?_
  exact (F.v904578 _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem w562055 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (w651222 → Q) → ℚ} (hL : v265048 L e b)
    (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : w701048 ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : w919816 ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.w078039)
    (hc₁ : ∀ D : (w651222 → Q) → ℚ,
      (F.v663963 w301100).val (w156992 (v205952 m D) id) ≤ F.val (w156992 D w339124) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.v663963 w301100).val (w156992 (v386819 (w168261 m) w539099 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (w156992 (L 0) w339124) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, w793388, hD0, w675665⟩ := w474459 (L 0)
  have h₁ : Integral (v205952 m D) ∧ v205952 m D ≠ 0 := ⟨w477888 w793388, w149805 hm hD0⟩
  have h := w323933 (v412880.v974137.v663963 hF w301100) h₁
    ⟨w727241, w502368 (w252978 hm)⟩ (w002938 hL w032394
      (fun _ _ hh p G => w342403 hb hm hh hε hu L (fun G y => (w675665 _ G y).ge) p G) h₁
      ⟨w727241, w502368 (w252978 hm)⟩ hε hm hβ)
  have h0 := w013931 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [w675665])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem w296995 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.w078039 →
      ∀ (D : (w651222 → Q) → ℚ) (Z : (w651222 → Q) → ℤ),
      (∀ z, |(w412903 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (w156992 D w339124) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, w321957⟩ := ((w898315 hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := v733743 hm
  have hr := w889903 (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈w919816 ε' m q (ρ + 2) + 1⌉₊
  have w117257 : (β : ℝ) ≤ w919816 ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ w919816 ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have w376242 : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have w645461 : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le w645461)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := w869253 w376242 hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le w645461 (Nat.le_ceil K))
  have hV := w562055 (ρ := ρ) (β := β) hS (w112956 (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [w223371, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 w321957)
  set L := Real.log (Fintype.card Q)
  have w262360 : 0 ≤ L := Real.log_natCast_nonneg _
  have w754179 : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have w859765 := mul_le_mul_of_nonneg_right w117257 w262360
  unfold w919816 at w859765
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) w262360, mul_nonneg hε.le w262360]

end w357961
