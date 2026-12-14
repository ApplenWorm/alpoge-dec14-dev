import P.M40161

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

section w358198
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem w559042 (top bot : B → σ) {c : B → ℤ}
    (Z : σ → w226370) (hc : ∀ β, c β = 0) : w975189 (w582202 top bot c) Z = Z := by
  funext α ω
  simp [w975189, w582202, hc]

private theorem w967550 {top bot : B → σ} (hs : w180949 top bot)
    (c : B → ℤ) (Z : σ → w226370) (β : B) :
    w975189 (w582202 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [w975189, w582202, hs.2]

private theorem w541930 [DecidableEq B] {top bot : B → σ}
    (hs : w180949 top bot) (c : B → ℤ) (Z : σ → w226370) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    w975189 (w582202 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      w626543 (w975189 (w582202 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [w626543, w967550 hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, w975189, w582202, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, w975189, w582202]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end w358198

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}

theorem w919035.w174597 (h : K.w919035) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → w226370} {z : σ → ℝ}
    (hs : w180949 top bot) (hB : Fintype.card B ≤ K.Q) (w512847 : w265253 Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.w544112) ≤ Real.exp (z (top β))) :
    ∃ g : w354531, w587580 (w982874 g Z) (w975189 (w582202 top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, w975856⟩ := w776761
  set ε := 2 * Real.exp (-K.w544112)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.w544112 + (-K.w544112 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.w544112) * Real.exp (-K.w544112 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.w544112)) *
            Real.exp (-K.w544112 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.w544112 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      w265253 (w975189 (w582202 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [w559042] using w512847
    | insert b s hb ih =>
      rw [w541930 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := w018676 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := w975856 Z _ z 0 _ w512847 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.w473987 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.w544112) := Real.exp_pos _
  nlinarith [h.w987722.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem w469295 {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → w226370) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : w180949 top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, w499190 (fun j => a (top β, j)) l ≤ w499190 (fun j => a (bot β, j)) l) :
    K.w876224 (w975189 (w582202 top bot c) Z) a y e i m ↔ K.w876224 Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, -⟩ :=
    w982958.w485728
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, w982958.w660772 K.level
      (w975189 (w582202 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ w982958.w660772 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w559042]
    | insert b s hb ih =>
      rw [w541930 hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, w626543]
      · have h := w018676 K.level
          (w975189 (w582202 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem w067947 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : w536022 dep → w226370) (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.w036615.v153197 β) = 0) :
    K.w876224 (G.v099498 dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.w876224 F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.v099498 dep z F =
      w975189 (w582202 (fun β : w036615 dep => ((β, false) : w536022 dep)) (fun β => (β, true))
        fun β => z (G.w036615.v153197 β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.v099498, w975189, w582202]
  rw [hfr]
  refine w469295 _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end w444176

end w403962.w816080
