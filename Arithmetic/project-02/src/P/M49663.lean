module
public import P.M78659
public import P.M41380
public import P.M11319
public import P.M90460
public import P.M68620

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {hT : w177396} {s : w119141} {d b m : ℕ}

private theorem w867160 {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem w084521.w906640 (hΓ : w436634 Γ) (hs : s.w026923)
    (hb : s.w841495 b) (hd : d ≤ b) {V : w084521 hT s d Unit} (hV : V.w841495 b) (hm : 0 < m)
    (hmb : m ≤ b) (w513829 : (w126701^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (w351366 : ((2 * V.w630835 * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).v377743 (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).w985024.trans (V.size_le ()))
  refine V.w658656 () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.w451231 ()).trans (Real.exp_le_exp.2 ?_))
    (hV.w084376 hΓ hs hb hd hm hmb w513829) (hV.w108367 hΓ hs hb hd hm hmb w513829)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at w351366
  linarith

theorem w973216 {Γ : ℕ → ℕ} (hΓ : w436634 Γ) (hT : w177396) :
    w346185 (w126701^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he w513829
  have hG := hΓ.1
  set K := w126701^[8] Γ
  have hK : w767388 K := hG.w812168 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.w985024
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (w126701^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.w812168 9).v269580 b).pos
    nlinarith
  refine X.w564025 hG hg hgb hdb hX hJ₀ he fun s hs w718680 V hV w295866 w693917 => ?_
  set b₁ := w126701^[6] Γ b
  have w664241 : b ≤ b₁ := hG.w150563 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.w413399 hG hT w718680 (hdb.trans w664241)
  set b₂ := w126701^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.w150563 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.w775925 (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.w775925 (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have w053760 : K b₂ ≤ w126701^[9] Γ b := by exact hG.w219179 (k := 8) (n := 3) (by norm_num) h₃
  have w351366 : 2 * W.w630835 * m ≤ w126701^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (w867160 hW.w630835 (hmb.trans (w664241.trans hb₁₂))).trans (h2.trans w053760)
  have w269974 : ∀ n : ℕ, n ≤ w126701^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [w295866, w693917]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans w513829
  have := w084521.w906640 hΓ hs (w718680.mono hb₁₂) (hdb.trans (w664241.trans hb₁₂)) hW hm
    (hmb.trans (w664241.trans hb₁₂)) (w269974 _ w053760) (w269974 _ w351366)
  rwa [w295866] at this

end w439130.w250134
