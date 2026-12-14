import P.M22223
import P.M18476
import P.M62411

namespace w439130.w402975

open MvPolynomial NumberField Height Module V.w618655 v518328

theorem w927869 (two : w266270) {G G₁ G' : ℕ → ℕ} (hG : w767388 G) (hL : Lift G₁ G') (w727006 : v074912.v602443 G)
    (w691511 : v633830 G G₁) (w342749 : w156824 G) : w858033 G' := by
  intro g M E ρ hM hE fin w641148 F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := w691511 (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.v073861 (i := 1) (hL.1.w188650 _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.w016201 i s
  have hz : X.x ∈ v248950 E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := w727006.2.2.2.2.2.2.2.2.1 X.w328027 s _ X.x X.T P rfl hX
      (w586498 (by omega) (hE P hP)) h
    exact free ⟨H, H₀, w586498 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, w524132 X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.v584922 n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := w149267 X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨w933120.w177947 h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.v904578 (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        w925042 X w727006.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := w641148 X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (w342749 (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.v707039 (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, w002415⟩, fun i => w586498 one (w721313 i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).v262091) F y sp).resolve_left
    fun h => free (w211533 (hG.up (hG.v073861 le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.v073861 (hG.v707039 le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.v707039 hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (w859535 F))
  rw [show v655071 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [v655071]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end w439130.w402975
