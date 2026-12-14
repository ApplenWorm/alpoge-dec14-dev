module
public import P.M28577
public import P.M84141
public import P.M67226

@[expose] public section

noncomputable section
namespace w439130.w329409

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.w056610 w439130.w056610.w659653

theorem w326190 (G : ℕ → ℕ) (h : w196772 G) :
    w620450 := by
  intro P m k N f w463900 ε hε
  obtain ⟨g₁, T, hb₁, w561230⟩ := w067544 P m k N f w463900
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    w262855 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ w561230
  obtain ⟨U, hU⟩ := w111388 P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb w463900 hpb hp F y hy with hE | w700477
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

theorem w543451 (G : ℕ → ℕ) (h : w891731 G) :
    w818979 := by
  intro P m k N f w463900 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := w067544 P m k N f w463900
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    w262855 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := w111388 P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have w475632 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y w995398 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg w463900 hp hqp F y hy with hex' | hle
  · rw [w995398] at hex'
    exact absurd hex' hex
  · rw [w995398] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem w829864 (G : ℕ → ℕ) (h : w771771 G) :
    w604355 := by
  intro P m f _ w463900 hind
  obtain ⟨g, T, hb, -⟩ := w067544 P m 0 (P.n + 1) f w463900
  obtain ⟨U, _, hU⟩ := w359627 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb w463900 hind F _ (w068481 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end w439130.w329409
