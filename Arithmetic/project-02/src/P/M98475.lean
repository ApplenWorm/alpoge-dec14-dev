module
public import P.M72369
import P.M35996
import P.M06258
import P.M13607

@[expose] public section

noncomputable section
namespace w439130.V.w214750
open w439130.V.w618655 w439130.v262029.w374723.w374404.w289150

private theorem w325184 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    w854558 g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact w450958.w586498 hg (w450958.w996726 (w450958.w721313 _)
        (w450958.w191211 (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      w450958.w586498 (by omega) (w450958.w721313 _), by simp⟩

private theorem w744220 (X : w289150) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem w198141 (expansion : w564828.v786994.w306177) (X : w289150) {g : ℕ} (hg : 2 ≤ g) :
    X.w901989 g X.D := by
  refine ⟨⟨X.vertical, w744220 X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact w325184 _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem w009076 (E : Finset Nat.Primes) : 0 ≤ v296260 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem w991492 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.v904578 (i := 2) (by have := hG.w397981 g; omega) (by have := hG.w877084 2 g; omega)

private theorem w688582 {G H G' : ℕ → ℕ} (hG : w767388 G) (hH : w767388 H) (hGH : ∀ b, G^[99] b ≤ H b)
    (w121703 : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := w991492 hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.v073861 h3
  have w110434 : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.v904578 w110434 h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := w121703 g

theorem w996746 : w165741 := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs w845670 hΦ
  have hs : X.s ≤ n := hs
  have hG : w767388 G := hA.1.1
  have hH : w767388 H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have w121703 : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', w472424, -⟩ := id w845670
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have w262821 : X.w131981 (8 * (g + 1)) (G (8 * (g + 1))) J :=
    w534579 X mono values hG hg₂ (w991492 hG g)
      (fun b _ => (hG.w324033 (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (w121703 b)))) w845670
  have hΦ₂ := w129896 X hΦ hg₂
  have hD := w198141 expansion X (g := 8 * (g + 1)) (by omega)
  have w351366 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (w688582 hG hH hGH w121703 g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans w472424.1 |>.trans_eq'
      (by push_cast; ring)
  have w688451 : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.w188650 _).trans' (by omega)
  have w513829 : 0 < J := by nlinarith
  have w749115 := w009076 E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (v296260 E + J / (2 * (g + 1))) J w262821 hΦ₂ hD.1 with w365541 | hbasis
  · exfalso
    have w741631 : X.w262278 H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (w991492 hH g)
        (fun b _ => (hH.w324033 (by norm_num) le_rfl).trans (w121703 b)) w845670
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, w444377, w763155, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (v296260 E + J / (2 * (g + 1))) J w741631 hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) w513829.le]) w365541
    have h1 := below X' E Φ' r' g₁ v' J (by omega) w444377 w763155 hv'
    have h0 : X.w481695 E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ v296260 E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have w771618 : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left w513829.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left w513829.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine w675670 X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end w439130.V.w214750
