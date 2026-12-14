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
  rw [← w678198 p N z s γ, w862496 p N w s (γ • s), hN]
  refine congrArg w225675 (w771558 p N _ _ _ fun v w573381 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ w573381)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem w378958 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    w225675 (w926984 p (w447294 K) w s) = w225675 (w926984 p (w447294 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine w168595 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem w515986 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    w225675 (w926984 p (w447294 K) w s) = w225675 (w926984 p (w447294 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine w168595 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end w756787

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem w389949 : v343061 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    v343061 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ v343061 (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem w240812 : w977391 2 K = w447294 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [w977391, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, w389949.1, w389949.2.1, w389949.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem w521706 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    w926984 2 (w977391 2 K) (w252820 2 y) s = w926984 2 (w447294 K) w s := by
  rw [w240812]
  refine w771558 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨w389949 (K := K).1 ▸ w568373 y _, w389949 (K := K).2.1 ▸ w568373 y _, w568373 y ∞⟩

theorem w683269 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    w926984 2 (w977391 2 K) (w786367 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [w786367, w521706 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    w144377 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), w357515 2 _ s ne]
  simp

theorem w810759 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = w926984 2 (w447294 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, w225675 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, w225675 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, w225675 (z j a) ^ 2 ≤
      w225675 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      w926984 2 (w977391 2 K) (w252820 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, w521706 h₀ h₁ h]
  let c : v174840 M := ⟨0, 0, 0, w360789 0, w327685.v665726⟩
  have count := w284285 (p := 2) 0 c z ∞
  simp only [c, w903466.v171606, w360789, w986523, w628217.w829192 _ _ _ c rfl, w865830, w722065 2 _ _ ∞, w683269,
    w159905, three] at count
  simpa using count
end Two

end w065490
end w357961.w080701
