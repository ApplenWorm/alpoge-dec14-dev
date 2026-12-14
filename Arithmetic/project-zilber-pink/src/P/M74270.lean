module
public import P.M96947
public import P.M94726
public import P.M92508
public import P.M25480
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w061780
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

def w417445 (D : v873289 W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  w381257 (Finset.range n) (fun i => D.w173384 (w883580.v036057 p (a i)) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂
    w381257 (Finset.range n) fun i => D.w173384 (w883580.v036057 p (c i)) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)

theorem w945975 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold w883580.v036057
  by_cases h : μ ∈ v383305 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : w911996 D)

theorem w517652 {n : ℕ} (E : w131897 → ZMod (p ^ n)) : v040221 p n ∘ E = E := by
  funext ω
  simp [v040221, ZMod.natCast_zmod_val]

theorem w811294 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    v050344 E (w255659 S n a E) := by
  have h := (w761562 S ha le_rfl hE).1
  rwa [w517652] at h

theorem w948699 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 (n + 1) a) (hc : w849085 (n + 1) c)
    {E₁ E₂ : w131897 → ZMod (p ^ (n + 1))} (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w080701.w623087 (w075987 W (n + 1) ![E₁, E₂]) (w372404 S (n + 1) a c E₁ E₂ v) (w417445 D (n + 1) a c E₁ E₂ v) := by
  have w904687 : w369767 fun ω α => ![E₁, E₂] α ω := w369767.w224264 hE
  have hl := (w418397 (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => w883580.v036057 p (a i), fun i => w883580.v036057 p (c i)]
  let x : Fin 2 → W.M.F := ![w255659 S (n + 1) a (w339665 E₁ E₂ v), w255659 S (n + 1) c (w734374 E₁ E₂ v)]
  have hγ : ∀ α i, w485894 p (γ α i) := by
    intro α i
    fin_cases α
    · exact w945975 ha i
    · exact w945975 hc i
  have hx : ∀ α, v050344 (v957874 (w500719 (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, w897501] using w811294 S ha hl.v206528
    · simpa [x, w310243] using w811294 S hc hl.snd
  have w752278 : ∀ α, w080701.w623087 (w532075 W (n + 1) (v957874 (w500719 (n + 1) v α) ![E₁, E₂])) (x α)
      (w901719 D (n + 1) (γ α) (v957874 (w500719 (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, w897501] using w784825 S ha hl.v206528
    · simpa [x, γ, w310243] using w784825 S hc hl.snd
  have key := w667821 w904687 (w500719 (n + 1) v) (w143666 _ v) γ hγ x hx w752278 hp
  rw [w352282.w540025, w352282.w540025] at key
  simpa [x, γ, w372404, w501155, w417445, w343065 (Nat.succ_pos n),
    w496182 (Nat.succ_pos n)] using key

end w883580.Cone.w061780
