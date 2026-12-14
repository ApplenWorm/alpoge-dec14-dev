module
public import P.M29231
public import P.M04584

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655

theorem w534463 (hF : w794688) (G : ℕ → ℕ) (h : w622430 G) :
    w818979 := by
  intro P m k N f w463900 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f w463900
  obtain ⟨g, q, p, hg, hbg, w652535, hp, hq, hqp⟩ :=
    w262855 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := w111388 P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have w475632 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y w995398 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg w652535 hp hqp F y hy with hex' | hle
  · rw [w995398] at hex'
    exact absurd hex' hex
  · rw [w995398] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end w439130.w056610.w659653
