module

public import P.M37836

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w120025 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} {S : w379801 h c p} {𝒢 : Set (h.W.M.F × h.W.M.F)}
    {A : ℝ≥0} {ρ γ : ℝ} (hI : Indep S 𝒢 A ρ γ) (z : h.W.M.F) (hz : v721114 h.toExt ρ z) (r : ℕ)
    (y u w : ℕ → h.W.M.F) (pt : ℕ → S.X) (w003997 : ∀ j < r, (y j, u j) ∈ 𝒢)
    (hw : ∀ j < r, v721114 h.toExt ρ (w j)) (hap : ∀ j < r, w355524 h.toExt {u j} {z, w j})
    (h0 : ∀ j < r, pt j = S.v885041 (A • (u j ⊞₂ w j))) (h1 : ∀ j < r, pt (j + 1) = S.v885041 (A • w j)) :
    S.b z (pt 0) - r * ((A : ℝ) * γ) ≤ S.b z (pt r) := by
  have key : ∀ n, n ≤ r → S.b z (pt 0) - n * ((A : ℝ) * γ) ≤ S.b z (pt n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < r := hn
      have ih' := ih hlt.le
      have hd := hI.drop (y n) (u n) (w003997 n hlt) z (w n) hz (hw n hlt) (hap n hlt)
      rw [← h0 n hlt, ← h1 n hlt] at hd
      push_cast
      calc S.b z (pt 0) - ((n : ℝ) + 1) * ((A : ℝ) * γ)
          = (S.b z (pt 0) - n * ((A : ℝ) * γ)) - (A : ℝ) * γ := by ring
        _ ≤ S.b z (pt n) - (A : ℝ) * γ := sub_le_sub_right ih' _
        _ ≤ S.b z (pt (n + 1)) := sub_le_comm.mp (abs_sub_le_iff.mp hd).1
  exact key r le_rfl

theorem w650926 (k : ℕ) (E : w541013 L) (hE : E.v364617 (k + 2)) (r : ℕ) (hr : (r : ℝ) ≤ E.Z) :
    (r : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  obtain ⟨-, hZT, hγ⟩ := hE
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w512847
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hβ := E.g.w751549
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ w019127).le
  have w630199 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := le_trans hZT (le_self_pow₀ hT (by omega))
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := le_trans hγ (inv_anti₀ (pow_pos w019127 _) w630199)
  rw [hA]
  calc (r : ℝ) * (E.g.β * E.Z * E.γ) ≤ E.Z * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        have w073504 : 0 ≤ E.g.β * E.Z := (mul_pos hβ w019127).le
        exact mul_le_mul hr (mul_le_mul_of_nonneg_left hγ' w073504) (mul_nonneg w073504 E.w104467.le) w019127.le
    _ = E.g.β * (E.Z ^ k)⁻¹ := by
        field_simp
        ring

end w920300.w541013.w262893.w202097

end
