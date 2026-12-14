module

public import P.M09151
public import P.M91186

@[expose] public section

namespace w920300.v850939

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def w676364 {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def w056662 (w646443 : ℕ → Type) (g : ∀ n, w646443 n → ℕ → ℝ) (ρ : ∀ n, F → Option (w646443 n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, w676364 (g n) (ρ n y) j

open scoped Classical in
noncomputable def w359749 (η : ℝ) (w646443 : ℕ → Type) (g : ∀ n, w646443 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (w646443 n)) (w501155 : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if w501155 i = τ then w697876 η (w676364 (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem w962640 {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, w697876 η (ψ y) s u = w697876 η (fun j => c * ∑ y, ψ y j) s u := by
  unfold w697876
  split_ifs <;> simp

theorem w840053 (η : ℝ) (w646443 : ℕ → Type) (g : ∀ n, w646443 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (w646443 n)) (w501155 : ι → G) (num start : ι → ℕ) (i : ι) :
    w129332 (w359749 η w646443 g ρ w501155 num start i) =
      w429289 η (w056662 (G := G) w646443 g ρ) w501155 num start i := by
  classical
  funext τ u
  simp only [w129332, w359749, w429289, w056662, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact w962640 η _ _ _ _
  · simp

theorem w499940 (η : ℝ) (w646443 : ℕ → Type) (g : ∀ n, w646443 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (w646443 n)) (w501155 : ι → G) (num start : ι → ℕ) :
    ∑ i, w129332 (w359749 η w646443 g ρ w501155 num start i) =
      w577524 η (w056662 (G := G) w646443 g ρ) w501155 num start := by
  rw [w961123]
  exact Finset.sum_congr rfl fun i _ => w840053 η w646443 g ρ w501155 num start i

theorem w769215 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (w646443 : ℕ → Type) (g : ∀ n, w646443 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (w646443 n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (w501155 : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    w701366 (fun w085426 => w920300.w417772 sh K0 T
        (w399389 e (w359749 η w646443 g ρ w501155 num start) w085426)) =
      w920300.w417772 sh K0 T (w577524 η (w056662 (G := G) w646443 g ρ) w501155 num start) := by
  classical
  have w583366 : ∀ n (o : Option (w646443 n)) (j : ℕ), β < ((j : ℝ) + 1) * η → w676364 (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have w073786 : ∀ n (o : Option (w646443 n)) (j : ℕ), |w676364 (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [w676364]
    | some t => exact hgb n t j
  have hX : ∀ i y, w733139 (w359749 η w646443 g ρ w501155 num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold w359749
      split_ifs
      · exact w052783 _ _ _
      · exact measurable_const
    · unfold w359749
      split_ifs
      · exact w510285 (Nat.cast_nonneg _) (w073786 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, w359749 η w646443 g ρ w501155 num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v w573381 => ?_⟩
    unfold w359749 at w573381
    split_ifs at w573381
    · exact w813335 hη (w583366 _ _) w573381
    · exact absurd rfl w573381
  rw [← w499940]
  exact w376045 sh K0 T e he _ hX hβ hA

end w920300.v850939
