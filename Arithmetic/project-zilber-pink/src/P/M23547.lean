module
public import P.M39079
public import P.M26343
public import P.M68164
public import P.M44414

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace w883580.Field.v690086.w998853
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

open Classical in
theorem w990370 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, w849085 n (w696289.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.v886128.v896483 P n w696289.b (w001849 w696289 E s) =
      w.v886128.v896483 P n w696289.b (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) s) := by
  rw [w178017.w190463 _ P hP, w178017.w190463 _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr w696289.j), i.2) o else E i o
  have w713276 : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr w696289.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {w696289.τ} = w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = w696289.τ
      · subst h; simp [H, w026286]
      · simp [H, w026286, Function.update_apply, h]
    · simp [H, w026286, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ w696289.τ →
      H (insert w696289.τ (insert a T)) = w026286 (H (insert w696289.τ T)) (none, a) (some (.inr w696289.j), a) s := by
    intro T a w404379 w288061
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, w026286, w404379, w288061]
      · simp [H, w026286, Function.update_apply, h]
    · simp [H, w026286, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), w696289.τ ∉ T →
      (w369767 fun o i => H (insert w696289.τ T) i o) ∧
        Cone.v896483 (w.v886128.sys P hP) n w696289.b (fun o i => H (insert w696289.τ T) i o) =
          Cone.v896483 (w.v886128.sys P hP) n w696289.b (fun o i => H {w696289.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact w883580.w572385.w440379 hE (w713276 w696289.τ) s
    | @insert a T w404379 ih =>
      intro hτ
      have w288061 : a ≠ w696289.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a w404379 w288061]
      refine ⟨w883580.w572385.w440379 ih'.1 (w713276 a) s, ?_⟩
      rw [← ih'.2]
      have w500537 : ∀ m, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ),
          w696289.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ w696289.b (some (.inr w696289.j), a) m μ := by
        intro m μ _
        simp [w646399.b, w696289.eq a w288061]
      have w800729 := Cone.w682671 (w.v886128.sys P hP) hb (w713276 a) (0 : Fin 2) w500537 1 s ih'.1
      rw [← w800729]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [w026286]
      · simp [w026286, Function.update_apply, hi]
  have w264725 : w001849 w696289 E s = H (insert w696289.τ (Finset.univ.erase w696289.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, w001849]
    · simp [H, w001849]
  rw [w264725, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem w696634 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.v886128.v896483 P sc.n w696289.b (w001849 w696289 E s) =
      w.v886128.v896483 P sc.n w696289.b (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) s) := by
  have hb : ∀ i, w849085 sc.n (w696289.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := w696289.w321324 i
    refine ⟨fun m => ?_, ⟨w696289.w056814.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [w646399.b, hz m hm']
  exact w990370 w696289 P hP sc.n hb E hE s

end w883580.Field.v690086.w998853
