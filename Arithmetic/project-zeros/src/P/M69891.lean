module
public import P.M09698
public import P.M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w259374

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w036405 (g : w328301) (x : W.M.F) : w225675 (g • x) = w225675 x := by
  unfold w225675
  conv_lhs => rw [← w834850 (X := W.M.F) g]
  exact dist_smul g x 0

theorem w328773 {A : w131897 → Γ} {A₀ : w131897 → Δ} (hu : w369767 (v908891 A A₀)) :
    ∃ N : W.M.F, w851296 W A = w851296 W (v908891 A A₀) ⊞₂ N ∧ w225675 N = w225675 (w851296 W A₀) := by
  obtain ⟨B, hB⟩ := w369767.w763413 hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := w036615.w528022 hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : w851296 W A = g • w851296 W (w886509 I₁) := by
    rw [← h1.top, ← w036615.v385934 (W := W) (⟨g, I₁⟩ : w036615)]
    unfold w036615.top; rw [v1]
  have e2 : w851296 W A₀ = g • w851296 W (w886509 I₂) := by
    rw [← h2.top, ← w036615.v385934 (W := W) (⟨g, I₂⟩ : w036615)]
    unfold w036615.top; rw [v2]
  have e : w851296 W (v908891 A A₀) = g • w851296 W (w886509 (I₁ ∪ I₂)) := by
    rw [← hB.top, ← w036615.v385934 (W := W) (⟨g, I₁ ∪ I₂⟩ : w036615)]
    unfold w036615.top; rw [v]
  refine ⟨g • w457746 W I₂, ?_, ?_⟩
  · rw [e1, e, ← w497732, ← v385934 hd]
  · rw [w036405, e2, w036405]
    have h1 := (w222774 (W := W) I₂).2
    have h2 := w761826 (W := W) (w977788 I₂)
    exact (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (h1.trans h2.symm)

theorem w987007 {A : w131897 → Γ} {A₀ : w131897 → Δ} (hu : w369767 (v908891 A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (w831599 A (G ⊞₂ ρ • w851296 W A₀)) (w851296 W A) ^ 2 ≤
      w225675 G ^ 2 + w225675 (w851296 W A) ^ 2 - 2 * (w530770 G (w851296 W (v908891 A A₀)) - w530770 G (w851296 W A₀)) + w225675 G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := w250976.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, w815254⟩ := w328773 (W := W) hu
  obtain ⟨hP, hP0⟩ := w878789 (W := W) hi
  set F₀ := w851296 W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := w140289 (X := W.M.F) A
  have hcc := w848504.w014900 hc.1 hc.2
  have hpr : ∀ u, w831599 A u = proj {y : W.M.F | v050344 A y} u := fun u => rfl
  have hfix : v050344 A₀ (ρ • F₀) := fun g hg => by
    rw [w027568, w866599 hl₀ g hg]
  have h0 : w831599 A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [w305512, w821894 hi hfix]
    exact (w999140 _).1 (w521195.smul (w386961 hl₀) ρ)
  have hy : w225675 (w831599 A z) ≤ w225675 G := by
    have h1 := (w576907 hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := w933315 G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold w225675
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have w887421 : w530770 (w851296 W (v908891 A A₀)) F₀ = w225675 F₀ ^ 2 := by
    have h3 : w530770 F₀ (w851296 W A) = 0 := by rw [w044525]; exact hP0
    rw [hP, w044525, w661912, show w530770 F₀ (F₀ ⊞₂ w851296 W A) = (w225675 F₀ ^ 2 + w225675 (F₀ ⊞₂ w851296 W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ w851296 W A) ^ 2) / 2 from rfl, w909958, h3, w809199]
    ring
  have w138866 : w530770 G (w851296 W (v908891 A A₀)) + ρ * w225675 F₀ ^ 2 ≤ w530770 z (w851296 W (v908891 A A₀)) := by
    have h := w828581 (w851296 W (v908891 A A₀)) G (ρ • F₀)
    rw [w659468, w887421] at h
    rw [w044525 z, w044525 G]; exact h
  set g := w225675 G with hg
  set s := w225675 F₀ with hs
  set i := w530770 G F₀ with hi'
  have hg0 : 0 ≤ g := w603083 _
  have hs0 : 0 ≤ s := w603083 _
  have w401770 : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := w248048 _ _
  have hz2 : w225675 z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, w909958, w889675, w659468]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have w342257 : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have w846707 : 0 ≤ t := by positivity
  have w221876 : 0 ≤ ρ * s ^ 2 + i + t := by
    have w802658 : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos w401770 w401770]
  have hzs : w225675 z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (w225675 z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (w225675 z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [w342257]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [w603083 z, sq_nonneg (w225675 z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (w603083 z) hs0]
  have w830813 : -(ρ * s ^ 2 + i + t) ≤ w530770 z N := by
    have h := w248048 z N
    rw [w815254] at h
    linarith [(abs_le.1 h).1]
  have w338755 : w530770 G (w851296 W (v908891 A A₀)) - i - t ≤ w530770 z (w851296 W A) := by
    have h := w828581 z (w851296 W (v908891 A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (w304560 hc.1 hc.2 z).2.2.2.2 (w851296 W A) (w866599 hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : w225675 (w831599 A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (w603083 _) hy 2
  have w654578 : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [w654578]
  nlinarith [hpc, hy2, w338755]

end w920300.Filter.w259374
