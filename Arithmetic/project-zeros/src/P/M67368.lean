module

public import P.M00513
public import P.M48366
public import P.M67785
public import P.M48343

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w867670

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem w815763 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (P : w131897 → (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (R : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (hPR : w369767 fun o => (P o, R o)) :
    v780494 (fun o => w177996 (w961946 (P o).2 (R o).2) (w927692 v (lift (w961946 (P o).1 (R o).1))) ≠
             w961946 (w177996 (P o).2 (w927692 v (lift (P o).1))) (w177996 (R o).2 (w927692 v (lift (R o).1)))) ≤
      sc.T ^ (-3 : ℝ) := by
  classical
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w216720 : 0 < sc.T ^ 4 := by positivity
  have w721042 : ∀ α, w369767 (v908891 (fun o => (P o).1 α) (fun o => (R o).1 α)) := fun α => by
    refine w723595 (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) ?_ _ hPR
    refine w904530
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) fun _ _ => rfl) ?_
    rintro ⟨a, b⟩
    exact ⟨((Pi.single α a, 0), (Pi.single α b, 0)), by simp⟩
  have w315701 : ∀ α, w369767 (v908891 (fun o => (R o).2 α) (fun o => (R o).1)) := fun α => by
    refine w723595 (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) ?_ _ hPR
    refine w904530
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) fun _ _ => rfl) ?_
    rintro ⟨a, z⟩
    exact ⟨((0, 0), (z, Pi.single α a)), by simp⟩
  let B₁ : Φ × Fin (r + 1) → w131897 → Prop := fun α ω =>
    ((((P ω).1 α + (((((R ω).1 α).val : ℕ) : ℤ) : ZMod (Q' α))).val : ℕ) : ℤ) ≠
      (((P ω).1 α).val : ℤ) + (((R ω).1 α).val : ℤ)
  let B₂ : Φ × Fin (r + 1) → w131897 → Prop := fun α ω =>
    ((((R ω).2 α + ((w927692 v (lift (R ω).1) α : ℤ) : ZMod (q α))).val : ℕ) : ℤ) ≠
      (((R ω).2 α).val : ℤ) + w927692 v (lift (R ω).1) α
  have hB₁ : ∀ α, v780494 (B₁ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := w250976.1 (w721042 α)
    have hi : Indep (fun o => (P o).1 α) (fun o => ((((R o).1 α).val : ℕ) : ℤ)) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hb : ∀ ω, |(((((R ω).1 α).val : ℕ) : ℤ) : ℝ)| ≤ q' α := fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
    refine (w955623 hu.1 hi hb).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q' α)))]
    rw [inv_mul_eq_div, le_div_iff₀ w216720]
    exact hQ' α
  have hF : ∀ α ω, |(w927692 v (lift (R ω).1) α : ℝ)| ≤ q α / sc.T ^ 4 := fun α ω => by
    have h := w102027 v w573381 (fun l => lift (R ω).1 (α.1, l)) (fun l => (q' (α.1, l) : ℝ))
      (fun l => ⟨Int.natCast_nonneg _, by
        show ((((R ω).1 (α.1, l)).val : ℤ) : ℝ) ≤ _
        rw [Int.cast_natCast]
        exact_mod_cast (ZMod.val_lt _).le⟩) α.2
    refine h.trans ?_
    have key : ∀ β, (3 : ℝ) ^ r * q' β ≤ q α / sc.T ^ 4 / (r + 1) := fun β => by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ w216720]
      calc (3 : ℝ) ^ r * q' β * (r + 1) * sc.T ^ 4 = 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 := by ring
        _ ≤ (q α : ℝ) := hq α β
    rw [Finset.mul_sum]
    calc ∑ l : Fin (r + 1), (3 : ℝ) ^ r * q' (α.1, l) ≤ ∑ _l : Fin (r + 1), q α / sc.T ^ 4 / (r + 1) :=
          Finset.sum_le_sum fun l _ => key _
      _ = q α / sc.T ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          push_cast
          ring
  have hB₂ : ∀ α, v780494 (B₂ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := w250976.1 (w315701 α)
    have hi : Indep (fun o => (R o).2 α) (fun o => w927692 v (lift (R o).1) α) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    refine (w955623 hu.1 hi (hF α)).trans ?_
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_div, mul_comm, ← div_div, div_self w190203.ne', one_div]
  have hsub : ∀ o, w177996 (w961946 (P o).2 (R o).2) (w927692 v (lift (w961946 (P o).1 (R o).1))) ≠
      w961946 (w177996 (P o).2 (w927692 v (lift (P o).1))) (w177996 (R o).2 (w927692 v (lift (R o).1))) →
      ∃ α, B₁ α o ∨ B₂ α o := fun o w713276 => by
    by_contra hg
    push Not at hg
    apply w713276
    have hl : lift (w961946 (P o).1 (R o).1) = lift (P o).1 + lift (R o).1 := by
      funext β
      have e := (hg β).1
      simp only [B₁, ne_eq, not_not, Int.cast_natCast] at e
      simpa [lift, w961946] using e
    rw [hl, w803060]
    funext α
    have e := (hg α).2
    simp only [B₂, ne_eq, not_not] at e
    simp only [w177996, w961946, Pi.add_apply]
    have e' : ((((R o).2 α + ((w927692 v (lift (R o).1) α : ℤ) : ZMod (q α))).val : ℕ) : ZMod (Q α)) =
        ((((R o).2 α).val : ℤ) + w927692 v (lift (R o).1) α : ℤ) := by
      rw [← e, Int.cast_natCast]
    rw [e']
    push_cast
    ring
  have hsum : ∑ α : Φ × Fin (r + 1), (v780494 (B₁ α) + v780494 (B₂ α)) ≤
      Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := by
    calc ∑ α : Φ × Fin (r + 1), (v780494 (B₁ α) + v780494 (B₂ α)) ≤ ∑ _α : Φ × Fin (r + 1), 2 * (sc.T ^ 4)⁻¹ :=
          Finset.sum_le_sum fun α _ => by linarith [hB₁ α, hB₂ α]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    norm_num
  have hs0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos w735590 _
  have w344415 : 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) < 2 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hs0.le (by norm_num)
    rw [hs] at h1
    have h2 : (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ 5000 :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (not_lt.2 (h2.trans hT)) h1
  have h2s : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have w429755 : (2 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) :=
      w344415.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right w429755 hs0.le
      _ = sc.T := by rw [← pow_succ, hs]
  calc v780494 (fun o => _) ≤ v780494 (fun o => ∃ α, B₁ α o ∨ B₂ α o) := w396271 hsub
    _ ≤ ∑ α, v780494 (fun o => B₁ α o ∨ B₂ α o) := w297962 _
    _ ≤ ∑ α : Φ × Fin (r + 1), (v780494 (B₁ α) + v780494 (B₂ α)) :=
        Finset.sum_le_sum fun α _ => w587899 _ _
    _ ≤ Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := hsum
    _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (sc.T ^ 4)⁻¹) := by gcongr
    _ ≤ sc.T * (sc.T ^ 4)⁻¹ := by nlinarith [inv_pos.2 w216720]
    _ = sc.T ^ (-3 : ℝ) := by
        rw [Real.rpow_neg w735590.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp

end w920300.v173046.w867670
