module
public import P.M29231
public import P.M04584

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655

theorem w063796 (hF : w794688) (G : ℕ → ℕ) (h : w386600 G) :
    w620450 := by
  intro P m k N f w463900 ε hε
  obtain ⟨g₁, T, hb₁, w561230⟩ := hF P m k N f w463900
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    w262855 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ w561230
  obtain ⟨U, hU⟩ := w111388 P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | w700477
  · exact absurd hE hex
  · have w475632 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at w475632
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end w439130.w056610.w659653
