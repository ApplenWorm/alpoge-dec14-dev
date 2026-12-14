module
public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M03209
public import P.M14663
public import P.M64003

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875

open w883580 w357961 w357961.w080701 w903466 w920300

theorem w278196 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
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
  obtain ⟨w929975, hA⟩ := w909358.w553334 hH
  obtain ⟨w010438, hB⟩ := w733775.w425681
  refine ⟨max w929975 w010438, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ w693152 w423161 ζ' hζ' y R D o ε hy hR1
    w043364 hD1 w750152 w122121 w687105 w316566 hε2 m Q A hm hQ w869645 hL hA' hprim w856897 _ w815254 hcop w924071 C Z w858106
  by_cases hσ : Fintype.card σ = 0
  · exact w565956.w986172 c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' w693152 w423161 ζ'
      hζ' y R D o ε hy hR1 w043364 hD1 w750152 w122121 w687105 w316566 hε2 m Q A hm hQ w869645 hL hA' hprim w856897 w815254 hcop w924071 C Z w858106
  obtain ⟨R₁, D₁, hR₁, hR₁', w731726, w167770, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' w693152 w423161 ζ' hζ' y R D o ε hy hR1 w043364 hD1 w750152 w122121 w687105 w316566 hε2
    m Q A hm hQ w869645 hL hA' hprim w856897 w815254 hcop w924071 C Z w858106
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.w297860, hmid.w687568]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.w265841
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have w426712 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) w426712 Z w858106.snd _ R₁ D₁ _ hap hR₁ w731726
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have w759487 : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine w883580.w178017.v090508.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end w920300.w636875
