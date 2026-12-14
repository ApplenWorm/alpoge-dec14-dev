import P.M57928
import P.M81979
import P.M09483

noncomputable section
namespace w439130.w056610.w325143
open NumberField Height MvPolynomial Module w408040

private lemma w066039 {m n : ℕ} {h R : ℝ} (hm : 0 < m) (hmn : 2 * m ≤ n) (h0 : 0 ≤ h)
    (hb : ((1 : ℕ) / m - 1 / (n + 1) : ℝ) * h ≤ R) : h ≤ n * R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hs : 1 / (n : ℝ) ≤ 1 / m - 1 / (n + 1) := by
    rw [div_sub_div _ _ hm'.ne' (by positivity), div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have hR : h / n ≤ R := by
    refine le_trans ?_ hb
    rw [Nat.cast_one, div_eq_mul_one_div h, mul_comm h]
    exact mul_le_mul_of_nonneg_right hs h0
  rw [div_le_iff₀ hn] at hR
  linarith

private lemma w252979 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {ι σ : Type} [Finite ι] (ρ : ι → MvPolynomial σ k) {ι' σ' : Type} [Finite ι']
    (τ : ι' → MvPolynomial σ' k)
    (c a b e : ℕ) :
    0 ≤ (a : ℝ) * (finrank k F * (v861911.w913095 ρ + c * v861911.w913095 τ) + finrank ℚ F) +
      b * Real.log |(discr F : ℝ)| + e := by
  have h1 : 0 ≤ v861911.w913095 ρ := logHeight_nonneg _
  have h2 : 0 ≤ v861911.w913095 τ := logHeight_nonneg _
  have hd : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h3 : 0 ≤ v861911.w913095 ρ + c * v861911.w913095 τ := by positivity
  positivity

theorem w866344 {w045661 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : v861911.w769028 w045661 𝒟 A B C) :
    w783839 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact w252979 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 1 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (w956669 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (w699089 s hs z z0 hz hg)
  have hσ : v861911.w913095 (w956669 s F).σ =
      finrank k F * v861911.w913095 (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) :=
    w381704 (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2)
  have hp : v861911.w743146 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [v861911.w743146]
  rw [hp, hσ, w381704] at hb
  have := w066039 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

theorem w193710 {w045661 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : w886199.v475981 w045661 𝒟 A B C) :
    w783839 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact w252979 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 0 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (w956669 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (w676851 s F) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (w699089 s hs z z0 hz hg)
  have hp : v861911.w743146 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [v861911.w743146]
  rw [hp, w381704] at hb
  have := w066039 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

end w439130.w056610.w325143
