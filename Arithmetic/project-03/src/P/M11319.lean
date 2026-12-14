module
public import P.M70316
public import P.M92048

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ}

theorem w084521.w841495.w084376 (hΓ : w436634 Γ) (hs : s.w026923) (hb : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Unit} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (w513829 : (w126701^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (w406514 s.σ.g 4)) :
    V.lam () ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : w767388 Γ := hΓ.1
  have w657158 : b ≤ w126701^[7] Γ b := hG.w150563 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (w406514 s.σ.g 4) => V.lam () ⟨v413650.v715385 s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.w306839 hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have w269974 := h.w184661 hΓ hs (hb.mono w657158) (hd.trans w657158) (hV.mono w657158) hm (hmb.trans w657158)
    (hG.w775925 hA (by norm_num)) (by exact_mod_cast hG.w775925 hc (by norm_num))
  have hle : (w126701^[7] Γ)^[100] (w126701^[7] Γ b) ≤ w126701^[8] Γ b :=
    hG.w219179 (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).w985024
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end w439130.w250134
