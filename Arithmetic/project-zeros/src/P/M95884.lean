module

public import P.M65327
public import P.M23067
public import P.M20100

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

def w167189 (sc : w816080) (G M w219439 δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + w648824.w729643 sc) * Real.sqrt M + e₀ + Λ * w001460 (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + w648824.w729643 sc) * M * w219439

theorem w796934 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → w189047} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ w413510 S₁ w480636 w219439 s : ℝ} (v : w889322 w (∀ α, ZMod (q α))),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ w219439 → w219439 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ w219439 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    v542217 v R D o → w648824.w974681 sc (w858600 h η P) v lo U δ →
    (∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, w551197 w sc (q₂ α) (w858600 h η P α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 v (w889322.v361912 fun α => (ζ α).tow889322) (δ' * Real.sqrt (Fintype.card σ))) →
    v974137 v S Λ e₀ →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / w480636)) + 2 ≤ S₁ → D ≤ w413510 / 10 ^ 9 →
    ∃ st : v568754 w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log w413510) (R + 20 * s * (1 + Real.log (s / w480636)) + 2)
        (o + 5 * w480636)
        (Real.sqrt (w167189 sc (∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α)) (Fintype.card σ) w219439 δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = v243971 1 q'' v ∧
        w648824.w974681 sc (w858600 h η P) st.y lo (U - 10 * Real.log sc.T) (δ + w648824.w729643 sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ w413510 S₁ w480636 w219439 s v hT _hc hSup w034648
    hσ w775035 w682156 hgp hU w908310 w630641 w779590 w100591 hQ hQl w775088 w831980 w865778 hle w245098 w181890 hs1 hsS hH hRS w868476
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w216720 : 1 ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have w051277 : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le w216720) hab)
  have w281578 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := w051277 (q₂ α) (q α) (w779590 α)
    linarith [w908310 α]
  have w742741 : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (w051277 (q'' α) (q₂ α) (w630641 α)) (w281578 α)
  have w775721 : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (w100591 α) (w051277 (q'' α) (q₂ α) (w630641 α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : w551197 w sc r (w858600 h η P α), w648824.w464626 ζ := fun α r _ h1 h2 =>
    (hSup (P α) (w034648 α)).2 r h1 h2
  choose w791557 w441292 using fun α => hcell α (q₂ α) (w775721 α) (w281578 α)
  choose w890194 w637320 using fun α => hcell α (q'' α) (w100591 α) (w742741 α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (w858600 h η P α)) ∧ Nonempty (w.w514595 sc (Q α) (w858600 h η P α)) :=
    fun Q _ _ w376242 α =>
      ⟨(hSup (P α) (w034648 α)).1 (Q α) (w376242 α).1 (w376242 α).2, (hSup (P α) (w034648 α)).1 (Q α) (w376242 α).1 (w376242 α).2⟩
  obtain ⟨w735835, hdist⟩ := w648824.w513065 hT hσ w775035 w682156 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := w858600 h η P) (p' := w858600 h η P) hgp hgp hU w908310 w630641 w779590 hQ hQl hex v w831980 w865778 w441292
    (hle w791557 w441292) w245098 w637320
  have w475902 : 0 < S₁ := lt_of_lt_of_le (by norm_num) w181890.w890057
  have w082940 : 0 < w480636 := lt_of_lt_of_le (one_div_pos.2 w475902) w181890.w458423
  have w463900 : 0 ≤ Real.log (s / w480636) :=
    Real.log_nonneg ((one_le_div w082940).2 (le_trans w181890.w922889 hs1))
  have w551013 : R ≤ S₁ := by nlinarith
  have w584661 := v477383.w662533 w181890 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH w551013
    (by simpa using hRS) w868476 w775088
  refine ⟨{ ζ := w890194, good := w637320, y := v243971 1 q'' v, rat := ?_, w305471 := ?_ }, rfl, w735835⟩
  · convert w584661 using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have w076856 : 0 ≤ w167189 sc (∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α)) (Fintype.card σ) w219439 δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg w076856 hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end w920300.v468098
