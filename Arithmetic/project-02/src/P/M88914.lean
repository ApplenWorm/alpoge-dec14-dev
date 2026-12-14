import P.M41286
import P.M35996

open NumberField Module w439130.V.w618655

namespace w439130.w705092.w541206
open Cone

theorem w167260 (w903181 : v746865.w920195) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : w803467 g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : w803467 g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (w903181.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem w666759 {Q : System} {s s' : ℕ} (h : Q.v074912 s) (hs : s ≤ s') : Q.v074912 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, v992012 s P → v992012 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem w726331 {H : ℕ → ℕ} (hH : w767388 H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.w397981 s)
  have a : 4 * g ≤ H^[3] s := hH.v904578 four (hg.trans (hH.w016201 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.v707039 a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.w089393 (hH.v049081 b (by omega)), hH.v435866 (hH.v049081 (x := 4 * g + 2) (by omega) c)⟩

theorem w006659 (w903181 : v746865.w920195) (w960936 : v636811) (w727006 : w717738 System.v602443)
    (w382262 : w717738 System.w738162) (w396544 : w746099) {G : ℕ → ℕ} (hG : w767388 G) (height : w992774 G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : w803467 g s (1 / (s + 1)) (w126701 (w126701 G) s) := by
  have hH := hG.w126701
  have le : s ≤ w126701 G s := (hH.v269580 s).le
  have h := w396544 g (w126701 G s) (1 / ((w126701 G s : ℕ) + 1)) (G (w126701 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := w960936 G (w126701 G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (w666759 size (hH.1 hg)) (w727006 g S Q co cell pos hQ) (w382262 g S Q co cell pos hQ)⟩
  refine w167260 w903181 h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := w726331 hH hg
  have one : w126701 G s ≤ (w126701 G)^[1] s := le_rfl
  have a : G (w126701 G s) ≤ (w126701 G)^[2] s := (hG.w464388 _).trans (hH.v073861 one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (w126701 G)^[8] s :=
    hH.v707039 (hH.up c₁ (by norm_num)) (hH.v707039 c₂ c₂)
  have c := hH.v707039 (hH.up a (by norm_num : 2 ≤ 9)) (hH.v904578 (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.w111181 (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem w038741 (w903181 : v746865.w920195) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → w803467 g s (1 / (s + 1)) (H s)) : w064392 := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, w167260 w903181 (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end w439130.w705092.w541206
