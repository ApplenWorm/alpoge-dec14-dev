module
public import P.M14741
public import P.M84430
public import P.M34673

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ}

theorem w084521.w841495.w108367 (hΓ : w436634 Γ) (hs : s.w026923) (hb : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Unit} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (w513829 : (w126701^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (w406514 s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨v413650.v513519 s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := w126701^[7] Γ
  have hH : w767388 H := hG.w812168 7
  have w240261 : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).w985024
  by_contra hlt
  obtain ⟨R, A, hR, hA, w890153⟩ := hV.w991501 hG hb hd hm hmb
  have hJ1 : ((w126701 Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ w240261) w513829
    exact_mod_cast hG.w775925 (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := w890153 () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.w365650 hT (not_le.1 hlt).le root
  have w657158 : b ≤ H b := (hH.v269580 b).le
  have hb2 : b ≤ H^[2] b := hH.w016201 2 b
  have w051453 : R ≤ H b := hG.w775925 (k := 1) hR (by norm_num)
  have w184933 : A ≤ H b := hG.w775925 (k := 1) hA (by norm_num)
  have w944985 : s.w841495 (H b) := hb.mono w657158
  have w974735 : ∀ {x : ℕ}, x ≤ w126701 Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.w970934 (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.w184661 hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (w974735 (τ.w179780 hG w944985)) (w974735 (τ.w554542 hG w944985 w051453))
    ((τ.w743188 hG w944985 w051453 w184933 hτ).mono (w974735 le_rfl)) rfl (fun _ => rfl)
  have w104099 : H^[100] (H^[2] b) ≤ w126701^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.w219179 (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w104099) w240261) w513829
  exact absurd hlt' (not_lt.2 this)

end w439130.w250134
