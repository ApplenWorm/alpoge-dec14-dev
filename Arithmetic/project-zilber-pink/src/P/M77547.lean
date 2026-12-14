module
public import P.M44968
public import P.M01722
public import P.M67268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

variable {Γ Δ : Type}

theorem w838518 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (v908891 Z Z') - H Z' ≤ Real.binEntropy (v780494 fun o => Z o ≠ f (Z' o)) +
      (v780494 fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := v724198.w181075 w512847 hZ'
  have hp := w063112.w291746 hI hI'
  have hpr : (v780494 fun o => Z o ≠ f (Z' o)) = w932335.v780494 fun x => Z (v973109 I x) ≠ f (Z' (v973109 I x)) :=
    w063112.w387598 hp (fun q => q.1 ≠ f q.2)
  rw [w063112.w507745 hp, w063112.w507745 hI', hpr]
  exact w932335.w376791 (fun x => Z (v973109 I x)) (fun x => Z' (v973109 I x)) f s (fun x => hs _)

theorem w694145 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (hZ' : Loc Z') : H (v908891 Z Z') = H (v908891 Z' Z) := by
  have h₁ : Loc (v908891 Z Z') := v724198.w863886 w512847 hZ' Prod.mk
  have h₂ : Loc (v908891 Z' Z) := v724198.w863886 hZ' w512847 Prod.mk
  refine le_antisymm (w899499 h₂ ?_) (w899499 h₁ ?_)
  · intro o o' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem w444771 {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have w646646 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem w006618 {X : w131897 → Γ} {X' : w131897 → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (w242663 : 0 ≤ τ) (hπ : (v780494 fun o => X o ≠ φ (X' o)) ≤ τ)
    (w463900 : Real.log t.card ≤ h) : H (v908891 X X') - H X' ≤ w001460 τ h ^ 2 := by
  have hF := w838518 hX hX' φ t ht
  have w452736 : 0 ≤ v780494 fun o => X o ≠ φ (X' o) := v724198.w814336 _
  have w237831 : (v780494 fun o => X o ≠ φ (X' o)) ≤ 1 := v724198.w019106 _
  have hb : Real.binEntropy (v780494 fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (w423174 w452736 w237831).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have w737203 : w131897 := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht w737203⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (v780494 fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ w463900 hcard w242663
  have hk : w001460 τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold w001460
    have : 0 ≤ τ * h := mul_nonneg w242663 (hcard.trans w463900)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem w460648 {K : Type} [Field K] (W : w058570 K) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (w242663 : 0 ≤ τ) (hf : (v780494 fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (v780494 fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (w851296 W Z) (w851296 W Z') ≤ 2 * w001460 τ h := by
  have h1 := w006618 w512847 hZ' f s hs w242663 hf hh
  have h2 := w006618 hZ' w512847 g s' hs' w242663 hg hh'
  rw [← w694145 w512847 hZ'] at h2
  have w532320 : 0 ≤ w001460 τ h := Real.sqrt_nonneg _
  have e1 : √(H (v908891 Z Z') - H Z') ≤ w001460 τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq w532320)
  have e2 : √(H (v908891 Z Z') - H Z) ≤ w001460 τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq w532320)
  have hd := w626059 (W := W) w512847 hZ'
  linarith

end w883580
