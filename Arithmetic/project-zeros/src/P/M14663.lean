module
public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w565956

open w883580 w357961 w357961.w080701 w903466 w920300

theorem w986172 : ∀ c : ℕ, ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : w131897 → ZMod (q' α)), w369767 X →
        |w225675 ((ζ' α h).Y X) ^ 2 - w081091 sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : σ × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.w726261 (Q j) (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω (Q j) (A j) X)) →
    ∀ (w856897 : σ → ℕ) [∀ α, NeZero (w856897 α)], (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q'), w369767 (v908891 C Z) →
      w.v090508 (w831599 Z (pre N ch q q' w856897 y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, w942090 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ w693152 w423161 ζ' hζ' y R D o ε hy hR1
    w043364 hD1 w750152 w122121 w687105 w316566 hε2 m Q A hm hQ w869645 hL hA' hprim w856897 _ w815254 hcop w924071 C Z w858106
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : w369767 (fun o => v482624 N ch q q' w856897 (C o, Z o)) := by
    let e : (v476208 N ch q w856897 × w441683 N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := v482624 N ch q q' w856897
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => v482624 N ch q q' w856897 (C o, Z o)) = e ∘ v908891 C Z := funext fun _ => rfl
    rw [h1]
    exact w858106.comp (w546029 e)
  have hfix : v050344 Z (y.Y fun o => v482624 N ch q q' w856897 (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : w851296 w.A.tow058570 C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : v476208 N ch q w856897) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact w246748 _
  have hpre : w831599 Z (pre N ch q q' w856897 y (S ^ 10).toNNReal C Z) = y.Y fun o => v482624 N ch q q' w856897 (C o, Z o) := by
    simp only [pre, hF, w903466.v171606, w903466.w360789]
    exact w565168.w606451 hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have w694113 : ∀ j, ∑ α ∈ A j, w942090 sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w944431 : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine w883580.w178017.v090508.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, w694113, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end w920300.w636875.w565956
