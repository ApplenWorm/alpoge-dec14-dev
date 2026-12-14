module
public import P.M44762
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w278127 {E₁ E₂ : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := w369767.surjective h (x, y)
  simp only [v908891, Prod.mk.injEq] at hω
  exact ⟨ω, hω.1, hω.2⟩

theorem w008232 (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, v957874 (g 0) ![E₁, E₂] ω = α * w339665 E₁ E₂ v ω + β * w734374 E₁ E₂ v ω) ∧
      (∀ ω, v957874 (g 1) ![E₁, E₂] ω = γ * w339665 E₁ E₂ v ω + δ * w734374 E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty =>
    refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [v957874, w339665, w734374, Fin.sum_univ_two]
      ring
    · simp [v957874, w339665, w734374, Fin.sum_univ_two]
      ring
    · have : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [this]
      exact hg.neg
  | coe s =>
    refine ⟨g 0 0, g 0 1 - g 0 0 * (s.val : ZMod (p ^ n)), g 1 0, g 1 1 - g 1 0 * (s.val : ZMod (p ^ n)),
      fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [v957874, w339665, w734374, Fin.sum_univ_two]
      ring
    · simp [v957874, w339665, w734374, Fin.sum_univ_two]
      ring
    · have : g 0 0 * (g 1 1 - g 1 0 * (s.val : ZMod (p ^ n))) - (g 0 1 - g 0 0 * (s.val : ZMod (p ^ n))) * g 1 0 =
          g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      rw [this]
      exact hg

theorem w580187 (x : ZMod (p ^ n)) : w117678 p 0 x = (x.val : ZMod p) := by
  simp [w117678]

theorem w855368 (x : ZMod (p ^ n)) (hx : w117678 p 0 x ≠ 0) : IsUnit x := by
  rw [w580187] at hx
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ x.val := fun h => hx ((ZMod.natCast_eq_zero_iff x.val p).2 h)
  have hcop : Nat.Coprime x.val (p ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hcop
  rwa [ZMod.natCast_zmod_val] at this

theorem w169733 (x : ZMod (p ^ n)) (hx : w117678 p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [w580187] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  push_cast
  rfl

end w883580.Cone
