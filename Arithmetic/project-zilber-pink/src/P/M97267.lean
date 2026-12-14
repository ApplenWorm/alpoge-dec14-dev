module
public import P.M49943
public import P.M25000
public import P.M96460
public import P.M37267
public import P.M00286
public import P.M08896
public import P.M10057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w379350 (w : w178017) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w849085 n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (w041845 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset v642603} (hd : Disjoint I I') {Γ Γ' : Type} {Z : w131897 → Γ} {X' : w131897 → Γ'} (w718250 : Loc Z)
    (w168011 : Loc X') (w512847 : w704569 Z (w886509 I)) (hZ' : w704569 (w886509 I) Z) (hX : w704569 X' (w886509 I')) (hX' : w704569 (w886509 I') X')
    {Θ w223361 : Type} [Fintype Θ] [Fintype w223361] {F F' : w131897 → σ → ZMod ((P : ℕ) ^ n)} {Q : w131897 → Θ} {Q' : w131897 → w223361}
    (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q'))) {η₁ : ℝ}
    (h₁ : dist (w851296 (w.core P).W' Z) (w851296 (w.core P).W' (v908891 F Q)) ≤ η₁)
    (h₁' : dist (w851296 (w.core P).W' X') (w851296 (w.core P).W' (v908891 F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (w242663 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, v780494 (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, v780494 (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.v896483 P n A (fun α o => F o α + F' o α) ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂
        T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I')
      (w.v896483 P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.v896483 P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * w001460 (2 * τ') (n * Real.log P)) := by
  have w732912 : w369767 F := (w250976.1 (w250976.1 hU).1).1
  have w024694 : w369767 F' := (w250976.1 (w250976.1 hU).2.1).1
  have w106705 : ∀ α, w849085 n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, w849085 n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (w041845 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := w560535 (w.sys P hP) w106705 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (w041845 α i μ)) w732912 w718250 w242663 hτ₁ hf
  have h₂' := w560535 (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (w041845 α i μ)) w024694 w168011 w242663 hτ₁ hf'
  have key := w368971 (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd w512847 hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [w178017.w220655 w P hP, w178017.w220655 w P hP, w178017.w220655 w P hP,
    ← (w.core P).w740514 w168011, ← (w.core P).w740514 w718250, ← w847150 (w.core P) I, ← w847150 (w.core P) I',
    ← (w.core P).w460046, ← (w.core P).w460046, ← (w.core P).w460046, ← (w.core P).w460046,
    ← (w.core P).w046540, ← (w.core P).w046540, ← (w.core P).w046540, ← (w.core P).w046540,
    ← (w.core P).w046540, (w.core P).w188693.dist_eq]
  exact key

end w883580
