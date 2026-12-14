module
public import P.M21999

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w547288
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem w293479 (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : w322504.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → v747052.Sub.v814383 v (fun k => (a k).elim ⊤ (w137331 y)) =
        w104239 v' fun k => (a' k).elim ⊤ (w137331 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := w622185.{u} v
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, w828466]
  unfold v747052.Sub.v814383
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, w837720]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, w137331, hy b, w560912.w767154, v747052.Sub.v345744, w837720,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem w654428 {I : Type*} (l : Filter I) (M : I → w322504.{u} ℚ) (hM : ∀ i, (M i).v296260 = 1)
    (y : ∀ i, A → (M i).F) (N : w322504.{u} ℚ) (hN : N.v296260 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (w173738 : ∀ a, ¬Z a → ∀ b, (z a).v008408 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      w803745 v → Tendsto (fun i => w083718 v (fun k => y i (a k)) β) l (𝓝 (w083718 v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => w322504.w553964 (M := M i) (v747052.Sub.v814383 v fun k => (a k).elim ⊤ (w137331 (y i)))) l
      (𝓝 (w322504.w553964 (M := N) (v747052.Sub.v814383 v fun k => (a k).elim ⊤ (w137331 z)))) := by
  obtain ⟨v', a', hs⟩ := w293479.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => w322504.w553964 (w104239 v' fun k => (a' k).elim ⊤ (w137331 (y' i)))) l
      (𝓝 (w322504.w553964 (w104239 v' fun k => (a' k).elim ⊤ (w137331 z')))) := by
    refine w887277 l M hM y' N hN z' (fun b => w173738 b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem w498769 {K : Type} [Field K] {M N : w322504.{u} K} {φ : M.tov747052.Hom N.tov747052} (hφ : w322504.w289513 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun k => w322504.w842033 φ (hφ Unit) (y k)) β = w083718 v y β := by
  have e : ∀ U : κ → M.Sub Unit, w104239 v (fun k => φ.app Unit (U k)) = φ.app ρ (w104239 v U) := fun U => by
    simp only [w104239, hφ.w962411, v747052.Hom.w294839]
  simp only [w083718, w704412, w322504.w829031, e, hφ ρ]

end w357961.w547288
