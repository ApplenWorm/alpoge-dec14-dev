module
public import P.M45721
public import P.M95510
public import P.M49943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w327327 (w : w178017 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → w131897 → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → w778835 w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.w293067 P n (w136914 (w.v072991 β) (dec α (e, θ))) = e) ∧
        w369767 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, v780494 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := w540589.w084876 (w.v072991 β) (P : ℕ) n (w.w834790 P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := w540589.w528022 (σ := σ)
    (fun c => w.w834790 P hP n (w.v072991 β c)) j hj.unit hX w512847 hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => w540589.w182845 (q := q α) (fun c => w.w834790 P hP n (w.v072991 β c)) j hj.unit,
    fun α => w540589.w385302 _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [w540589.w293879 w hP n]
    exact w540589.w202938 _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem w990789 (w : w178017 L) {β : L ≃ₐ[ℚ] L} {ω : v052466} {S : ℝ} (hS : 1 ≤ S) (hω : w.w231743 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.w323743 ω S n q) {X : (α : σ) → w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) :
    w.w733139 ω S n a fun α => w.w623945 β (X α) := by
  obtain ⟨hA, hcard, w463900⟩ := hst
  obtain ⟨w673151, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.w966344 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [w178017.w623945, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, w463900 P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have w125084 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have w773064 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, w768789, w951392, iN, E, Q, dec, -, w418967, w089491, -, hpr⟩ := w327327 w (β := β) hX
    (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (w188743 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) w125084
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : w369767 (v908891 (fun o α => E α o) (fun o α => Q α o)) := w063112.w523873 w089491 e
  refine ⟨E, w063112.w812984 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.w293067 P n (w.w623945 β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.w293067 P n (w136914 (w.v072991 β) (X α o))
    rw [heq, w418967]
  have w190203 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have w604799 := (hq α).2 P hP
  calc v780494 (fun o => E α o ≠ w.w293067 P n (w.w623945 β (X α) o))
      ≤ v780494 (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ v918804 S := by
      rw [div_le_iff₀ w190203, v918804, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have w773064 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end w883580.Field.v690086
