module
public import P.M25398
import P.M99356

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace w357961.w080701
namespace w065490
open w903466 w904492 Classical
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

abbrev w447294 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section w756787
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w168595 (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    w225675 (w926984 p N w s) = w225675 (w926984 p N z s) := by
  have w573381 : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v w573381
    rw [← hN] at w573381
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 w573381
    rw [inv_smul_smul, h u hu]
  have e := w678198 p N z s γ
  rw [hN] at e
  rw [w862496 p N w s (γ • s), w771558 p N w _ _ w573381, e]

variable {z w : OnePoint K → M.F}

theorem w378958 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    w225675 (w926984 p (w447294 K) w s) = w225675 (w926984 p (w447294 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine w168595 γ ?_ ?_ s
  · simp only [w447294, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v w573381
    simp only [w447294, Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem w515986 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    w225675 (w926984 p (w447294 K) w s) = w225675 (w926984 p (w447294 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine w168595 γ ?_ ?_ s
  · ext v
    simp only [w447294, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v w573381
    simp only [w447294, Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end w756787

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem w389949 : v343061 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    v343061 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ v343061 (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [v343061]

omit [Infinite K] in
theorem w240812 : w977391 2 K = w447294 K := by
  obtain ⟨e0, e1, w070244⟩ := w389949 (K := K)
  ext v
  simp only [w977391, w447294, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr w070244)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, w070244⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem w521706 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    w926984 2 (w977391 2 K) (w252820 2 y) s = w926984 2 (w447294 K) w s := by
  obtain ⟨e0, e1, w070244⟩ := w389949 (K := K)
  rw [w240812]
  refine w771558 2 _ _ _ s fun v w573381 => ?_
  simp only [w447294, Finset.mem_insert, Finset.mem_singleton] at w573381
  rcases w573381 with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, w568373], by rw [h₁, ← e1, w568373], by rw [h, ← w070244, w568373]]

theorem w683269 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    w926984 2 (w977391 2 K) (w786367 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, w070244⟩ := w389949 (K := K)
  have w501155 (t : OnePoint (ZMod 2)) : w786367 (K := K) 0 z j (v343061 2 t) = t.elim 0 (z j) := w568373 _ t
  have w254759 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [w240812, w144377 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), w357515 2 _ s w254759,
    ← e0, ← e1, w501155, w501155]
  · rfl
  · intro v
    simp only [w447294, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v w573381 hv'
    simp only [w447294, Finset.mem_insert, Finset.mem_singleton] at w573381 hv'
    obtain rfl : v = ∞ := by tauto
    rw [← w070244, w501155]
    rfl

theorem w810759 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = w926984 2 (w447294 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, w225675 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, w225675 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, w225675 (z j a) ^ 2 ≤
      w225675 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      w926984 2 (w977391 2 K) (w252820 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, w521706 h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : v174840 M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, w360789 0, w327685.v665726⟩, rfl, rfl⟩
  have hp := w284285 0 c z ∞
  simp only [hc, hc', w903466.v171606] at hp
  have star (j : OnePoint (ZMod 2)) : (v090231 2 (w977391 2 K) (w786367 0 z j)).w467236 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [w628217.w829192 (hz := hc), w865830, w683269]
  simp only [star, w722065 _ _ _ ∞, w683269, w360789, w986523] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : w225675 (w926984 2 (w977391 2 K) (w159905 z a b) ∞) =
      w225675 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [w159905, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end w065490
end w357961.w080701
