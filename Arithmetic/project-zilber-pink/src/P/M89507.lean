module
public import P.M64671
public import P.M62200
public import P.M80005
public import P.M52582
public import P.M25131
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w284673
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w651274

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

theorem w052466 {K : Type} [Field K] {M : w322504.{0} K} {m : ℕ} (D₁ D₂ : w904492.v999155 M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem w000348 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D)
    (h3 : 3 * τ ≤ w453407)
    {t : ℝ} (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : v780494 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ w453407 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, w704569 (V (some γ)) Z) :
    ∃ y : w.W.M.F, w327685 y (w280600 w139207 T) ∧ dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
      w225675 y ^ 2 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ w120109 : w904492.v999155 w.W.M (k + 1), (∀ v : Fin k, w120109.g v.castSucc = D.g v) →
        (∀ v : Fin k, w120109.z v.castSucc = D.z v) → (∀ v : Fin k, w120109.R v.castSucc = D.R v) →
        w120109.g (Fin.last k) = w904492.w004295 (OnePoint.infty : OnePoint L) → w120109.z (Fin.last k) = y →
        w120109.R (Fin.last k) = w280600 w139207 T →
        2 * k * w609311 n b j w501155 A₀ t -
            w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have w532320 : 0 < k := by have := hI.hk; omega
  have w942730 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have w316566 : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have w446405 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists ω (hI.w833458 ⟨0, w532320⟩) w316566
    obtain ⟨E, hE⟩ := hI.w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, w595624, hny⟩ := w784215 w hI.hT hI.w342570 hI.w916902 w038255 ht Z w512847 hΘ
  have w404693 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w400455 w176568; positivity
  have w354103 : 0 ≤ w139207 := by linarith [hI.w342570]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold w522369
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro w120109 w003901 w201816 w542852 hgl w147078 w428503
  have w065041 := hI.w065041
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (w139207 * T)]
  have hB0 : 0 ≤ B := (w883580.Field.Ext.w488754 _ (hI.hfin ⟨0, w532320⟩)).trans (hI.hD ⟨0, w532320⟩)
  have w643909 : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (w280600 w139207 T : ℝ) ≤ R := by
    unfold w280600
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w139207 ^ 2 * T ^ 2 by positivity)
    linarith
  have w351202 : w.v319926 y ≤ R := by linarith
  obtain ⟨E₁, w806276, w833849, w967998, w546406, w859088, w770429, w647923⟩ :=
    w728911 w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.w463900 hI.w916902 w643909 hI.hΛ y hyf hyI hR₁ w351202
  obtain ⟨-, w592256⟩ := w232938 w ω hI.hω E₁
  have w264725 := v052466.w600634 ω Finset.univ (fun _ => ε) _ fun v _ => hI.w833458 v
  have hc := v052466.w953472.v873474 ω (v052466.w953472.v873474 ω hI.w968356 w264725) w592256
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, w572634, ⟨w490272, w580464⟩, w071020⟩ := v052466.w953472.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.w968356
      unfold v052466.w953472 at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have w140879 : P ∈ w.w467740 := hI.hω w572634
  obtain ⟨w730869, w515585⟩ := hI.w058702 P w572634
  have key := w685842 hI h3 w572634 w730869 w515585 w490272 (fun v => w580464 v (Finset.mem_univ v) w730869 w515585) w038255 ht Z
    w512847 hΘ κ hκ A₀ w257781 hA E₁ w806276 w833849 w967998 (by rw [w859088]; exact w595624 P w140879)
    (fun hP nd hnd w908846 z hz s p hp => w071020 hP nd hnd w908846 z hz s p hp)
  have w214820 : E₁.tov999155 = w120109 := by
    apply w052466
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, w833849, hgl, w274179]
      | cast v => rw [E₁.cast, w806276, w003901, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [w859088, w147078]
      | cast v => rw [w967998, w201816]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [w770429, w428503]
      | cast v => rw [w546406, w542852]
  have hh : E₁.h w.W.mass = w120109.v565840 := by rw [← w214820]
  rw [hh] at key
  exact key

end w883580.Field.v690086.w284673
