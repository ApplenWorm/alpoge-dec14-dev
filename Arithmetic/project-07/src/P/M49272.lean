module
public import P.M94211

@[expose] public section

noncomputable section
namespace w439130.w843312
open w387988.w897473 Finset

namespace w137448

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w816154 (l : ι) (j : 𝓑.v185394) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.w871231, P.w981607]
  simp

theorem w155532 (l : ι) (j : 𝓑.v185394) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.w286263, w816154, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.v901826 (.inl j)) = 0 := by
    rw [v938478.v901826, map_sub, Y.w286263, w816154, sub_zero]
  rw [v938478.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem w292199 (p : 𝓑.v185394 ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.w871231]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem w186017 (l : ι) (j : 𝓑.v185394) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w292199, w155532, smul_zero, zero_add, ih]

theorem w212348 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem w426649 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem w524586 (l : ι) (n : ℕ) : Y.v798554 l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (v688224 P l j) • Y.kernel (.inl j)) := by
  have h := w426649 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, v688224 P l j • Y.kernel (.inl j))
  have hs := w212348 (Y.pd (.inr l)) n Finset.univ
    (fun j => v688224 P l j • Y.kernel (.inl j))
  rw [v938478.v798554, h, hs]
  simp only [w186017]

variable {Y} {e : ℕ} (Φ : w233111 Y e)

theorem w403415 {f : Y.E} (hf : f ∈ Φ.O) : Φ.v915987 f = Φ.mat ⟨f, hf⟩ := by
  simp [w233111.v915987, hf]

theorem w655789 (p : 𝓑.v185394 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.w050415 p f hf)

theorem w496192 (p : 𝓑.v185394 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.v915987 ((Y.pd p)^[n] f) = (Φ.v915987 f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.w050415 p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.w678673 p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.w050415 p f hf), w403415 Φ (Φ.w050415 p f hf), w403415 Φ hf, h,
      Matrix.map_map]
    rfl

theorem w587934 {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.v915987 (f - g) = Φ.v915987 f - Φ.v915987 g := by
  rw [w403415 Φ (sub_mem hf hg), w403415 Φ hf, w403415 Φ hg, ← map_sub]
  rfl

theorem w366196 (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.v915987 (c • f) = c • Φ.v915987 f := by
  rw [w403415 Φ (Subalgebra.smul_mem _ hf c), w403415 Φ hf, ← map_smul]
  rfl

theorem w969406 {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.v915987 (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.v915987 (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [w403415 Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [w403415 Φ (hf _)]

end w137448

open w137448 in
theorem w349655 : w137448 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.w621610
  have hsum : ∀ j, (P.pd (.inr l))^[n] (v688224 P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [w524586, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    w366196 Φ _ (sub_mem (w655789 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    w587934 Φ (w655789 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    w496192 Φ _ n (hK _), w969406 Φ _ _ hsum]
  simp only [w366196 Φ _ (hK _)]

end w439130.w843312
