module

public import P.M74048
public import P.M01645
public import P.M80881
public import P.M17602

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w873488 (S : w911996 D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ) {B : w036615} {G : w131897 → Γ} (hG : B.Is G) {G' : w131897 → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (w851296 W G) (w851296 W G') ≤ η₁) {F : w131897 → σ → ZMod (p ^ n)} (hU : w369767 (v908891 F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, v050344 G' y₁ ∧ dist y y₁ ≤ η₃) (w310462 : ∃ y₀ : W.M.F, B.w662836 y₀ ∧ dist y y₀ ≤ η₂)
    (w768197 : ∃ z₀ : W.M.F, B.w932892 W z₀ ∧ dist (w883580.Cone.v896483 S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (v815277 W B ϱ (y ⊞₂ w883580.Cone.v896483 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ w883580.Cone.v896483 S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, w461360⟩ := hy
  obtain ⟨y₀, hy₀, w958455⟩ := w310462
  obtain ⟨z₀, hz₀, w551050⟩ := w768197
  have w501435 := w604777 S hA w041845 hU hy₁ u φ
  generalize w883580.Cone.v896483 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at w501435 ⊢
  generalize w883580.Cone.v896483 S n A F = m at w501435 w551050 ⊢
  have ho := (w036615.w224517 (W := W) B).smul ϱ
  have w651705 : v815277 W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.w527326 (ho.w867545 ((w036615.w224517 B).w305559 (w036615.w626181 hy₀) ϱ)
      ((w036615.w224517 B).w305559 (w036615.w043260 hz₀) ϱ))
  have w237077 : ∀ a b : W.M.F, dist (v815277 W B ϱ a) (v815277 W B ϱ b) ≤ dist a b := fun a b => by
    unfold v815277
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = w851296 W G := hG.top
  have hswap : dist (ϱ • w851296 W G) (ϱ • w851296 W G') ≤ ϱ * η₁ := by
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (v815277 W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • w851296 W G') ⊞₂ ϱ • B.v480196 W) ≤ η₃ + ϱ * η₁ := by
    rw [← w501435]
    unfold v815277
    rw [htop]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w903466.w933315 _ _ _ _).trans (add_le_add ?_ hswap)
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w461360
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • w851296 W G') ⊞₂ ϱ • B.v480196 W) (v815277 W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold v815277
    rw [htop]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w903466.w933315 _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact w461360
  have d3 : dist (v815277 W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (w903466.w933315 _ _ _ _).trans (by linarith)
    calc dist (v815277 W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (v815277 W B ϱ (y ⊞₂ m)) (v815277 W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [w651705]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((w237077 _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (v815277 W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • w851296 W G') ⊞₂ ϱ • B.v480196 W)
    (v815277 W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end w920300.v493898
