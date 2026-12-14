module
public import P.M43542
public import P.M20199

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module w439130.V.w618655

theorem w711873 : w451656 := by
  intro Γ Γ' w513829 hL g k _ _ θ r ι ι' _ ρ hρ ω G w217862 w005232 w270241 w947525 K _ _ o ζ hgen σ hσ w240261 F E _ _ _ _ _ _ _ _ N
  have hΓ : w767388 Γ := w513829.1
  have hr : r + 1 ≤ g := w270241.2.2.2.1
  set d := finrank ℚ F with w760176
  set w962158 := (discr F).natAbs with w586710
  have hd : d ≤ w962158 := w623602 F
  have w547519 : 1 ≤ w962158 := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := w288926 hΓ G σ (a := Γ g) (hr.trans (hΓ.w016201 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * w962158) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP w365465 hN => ?_⟩
  · set b := g + N + w962158
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.v073861 hg
    have w754179 : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.w907279 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.w397981 b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.v904578 h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have w469849 : Γ g * N ≤ Γ^[2] b := hΓ.v904578 h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.v049081 h3 w469849
    have h3D : 3 * w962158 ≤ Γ^[3] b := hΓ.v904578 h3 (hΓ.up (show w962158 ≤ Γ^[0] b by show w962158 ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.v073861 (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * w962158) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.v049081 h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * w962158) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.v904578 (hΓ.up hp1 (by norm_num)) hp2
    have w634891 : Γ g * d + 3 ^ (Γ g * N) * (3 * w962158) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.v707039 (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.w907279 9 w634891
    have w462571 : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * w962158) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.v049081 hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (w513829.lift (i := 0)).le (hΓ.v904578 (hΓ.up w754179 (by norm_num)) w462571) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, w004607, w795580, w774704⟩ :=
      hL g k θ r ι ι' ρ hρ ω G w217862 w005232 w270241 w947525 K o ζ hgen σ hσ w240261 F E z P hP w365465
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ w004607 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ w795580
    · refine w040336 y w547519 (x := Γ g * ω.w166049 z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (w962158 : ℝ) := by
          rw [w586710, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [w300917, h2] using w774704

end w387988.w430892
