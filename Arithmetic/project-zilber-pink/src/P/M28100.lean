module
public import P.M30483
public import P.M74610
public import P.M77977
public import P.M31066
public import P.M48304

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w775997
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w779773 (w : w178017 L) (sc : w816080) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, w849085 sc.n (a k)) {V : σ → w131897 → 𝓞 L} {x : w.W.M.F} (h : w.w937997 sc a V x) :
    w.w937997 sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, v052466.w953472.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨w904687, w655835⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have w745764 : w369767 fun o k => E (e'.symm k) o := w369767.v182645 (by convert w904687) e'.symm.injective
  have hp' : ∀ α τ', v780494 (fun o => E (e'.symm (α, τ')) o ≠ w.w293067 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := w655835 (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert w745764, hp'⟩
  have hb := w883580.w775997.w315236 w.v886128 P sc.n e' ha w745764
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (w381257 Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P sc.n (a (e t.1, t.2)) (E t)) =
      w381257 Finset.univ fun k => w.v886128.v439092 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.v040221 P x)) hb').le.trans hd

theorem w605293 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) {w166199 w073512 : ℕ} [NeZero w166199] [NeZero w073512]
    {X : w131897 → w778835 w.D w166199} {Y : w131897 → w778835 w.D w073512} (h : w369767 (v908891 X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) * w073512 ≤ τ * w166199) :
    v780494 (fun ω => w.w623945 1 (w.w425505 w501155 X fun o => -(π * w.w623945 w501155 Y o)) ω ≠
      w.w623945 1 X ω + (w501155⁻¹ • (-π)) * w.w623945 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := w250976.1 h
  have hb := w.w949725.w451471 w501155
  set t : w131897 → 𝓞 L := fun o => -(π * w.w623945 w501155 Y o) with w467053
  have hi : Indep X t :=
    hXY.mono (w063112.w656511 X)
      (w063112.w733382 Y (fun y => -(π * w136914 (w.v072991 w501155) y)))
  have hc0 : 0 ≤ w.w809109 ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, w154501 (w.v072991 w501155) (t o) ≤ ⌊w.w809109 ^ 3 * NumberField.house (π : L) * w073512⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : w154501 (w.v072991 w501155) (t o) = w154501 (w.v072991 w501155) (π * w.w623945 w501155 Y o) := by
      simp [w467053, w154501, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.w387984 π _).trans ?_
    have hY : (w154501 (w.v072991 w501155) (w136914 (w.v072991 w501155) (Y o)) : ℝ) ≤ w073512 := by
      exact_mod_cast (w861661 (w.v072991 w501155) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := w155340 (w.v072991 w501155) hX hi hB
  have hsub : ∀ ω, (w.w623945 1 (w.w425505 w501155 X t) ω ≠ w.w623945 1 X ω + (w501155⁻¹ • (-π)) * w.w623945 1 Y ω) →
      w136914 (w.v072991 w501155) (w251105 (w.v072991 w501155) (X ω) (t ω)) ≠ w136914 (w.v072991 w501155) (X ω) + t ω := by
    intro ω w713276 heq
    apply w713276
    have h1 : w.w623945 w501155 (w.w425505 w501155 X t) ω = w.w623945 w501155 X ω + t ω := heq
    rw [w.w453859 w501155, w.w453859 w501155 X] at h1
    have h2 := congrArg (fun z => w501155⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, w467053]
    simp only [w.w453859 w501155 Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (w357961.w080701.v724198.w344807 hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < w166199 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w166199)
  have hfl : (⌊w.w809109 ^ 3 * NumberField.house (π : L) * w073512⌋₊ : ℝ) ≤ w.w809109 ^ 3 * NumberField.house (π : L) * w073512 :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def w730396 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {w166199 w073512 : σ → ℕ}
    (A : Finset σ) (U : ∀ α, w131897 → w778835 w.D (w166199 α)) (w249891 : ∀ α, w131897 → w778835 w.D (w073512 α)) :
    ∀ k : σ ⊕ σ, w131897 → w778835 w.D (w883580.w775997.w343640 w166199 w073512 k)
  | .inl β => if β ∈ A then w.w425505 w501155 (U β) (fun o => -(π * w.w623945 w501155 (w249891 β) o)) else U β
  | .inr β => w249891 β

end w883580.Field.v690086.w775997
