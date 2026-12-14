module

public import P.M85937

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def w076362 (E : Finset ℝ) : Finset (w992292 E) := {.inl false, .inl true}

def v929462 (E : Finset ℝ) : Finset (w992292 E) := univ.erase (.inl true)

theorem w957140 : .inl false ∈ w076362 E := mem_insert_self ..

theorem w379041 : .inl false ∈ v929462 E := by simp [v929462]

theorem w764661 {q : Option (κ × E)} : w915689 q ∈ w076362 E ↔ q = none := by cases q <;> simp [w915689, w076362]

theorem w266319 {q : Option (κ × E)} : w915689 q ∈ v929462 E ↔ q ≠ none := by cases q <;> simp [w915689, v929462]

private theorem w374997 (Y : Setoid Ω) {a b : Ω} (h : a = b) : Y a b := h ▸ Y.refl' a

namespace v479324
variable (C : v479324 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : w034878 κ E Ω} {R' : w034878 κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem w983495 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.v494687 R' fun i => β i + C.φ.g (w076362 E) * Real.log lo) ≤ C.v494687 R fun i => β i + C.φ.g univ * Real.log m := by
  have hnum (x : Ω') : Nonempty (Fin lo ↪ {c // ∃ ω, τ c ω = x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hlo x)
  let num (x : Ω') := (hnum x).some
  choose pre hpre using fun x h => (num x h).2
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin m) := ⟨num (Classical.arbitrary _) ⟨0, h0⟩⟩
  have key (q : Option (κ × E)) (a b : Ω' × Fin lo) (hc : (num a.1 a.2).1 = (num b.1 b.2).1)
      (h : R q (pre a.1 a.2) (pre b.1 b.2)) : w614606 R' (w076362 E) (Fin lo) q a b := by
    have h1 : R' q a.1 b.1 := by
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, ← hc]
      exact (hτ ..).2 h
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := w764661.1 hq
    obtain ⟨x, h⟩ := a
    obtain ⟨x', h'⟩ := b
    obtain rfl : x = x' := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have h := C.w321003 (R' := w614606 R' (w076362 E) (Fin lo)) (R := w614606 R univ (Fin m))
    (fun a => (pre a.1 a.2, (num a.1 a.2).1)) (fun a b hab => ?_) (fun q a b h => key q a b (h.2 (mem_univ _)) h.1) β
  · simpa only [C.w796751 _ w957140, C.w796751 _ (mem_univ _), Fintype.card_fin] using h
  · have h := key none a b (Prod.ext_iff.1 hab).2 (w374997 _ (Prod.ext_iff.1 hab).1)
    exact Prod.ext (ht' _ _ h.1) (h.2 (w764661.2 rfl))

include hτ ht ht' in
open Classical in
theorem w135826 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.v494687 R fun i => β i + C.φ.g (w076362 E) * Real.log m) ≤
      C.v494687 R' fun i => β i + C.φ.g (v929462 E) * Real.log m + C.φ.g (w076362 E) * Real.log hi := by
  have hnum (x : Ω') : Nonempty ({c // ∃ ω, τ c ω = x} ↪ Fin hi) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hhi x)
  let num (x : Ω') := (hnum x).some
  have hinj {x x' : Ω'} (h : x = x') {c c'} (hc : num x c = num x' c') : c.1 = c'.1 := by
    subst h
    exact congrArg Subtype.val ((num x).injective hc)
  have : Nonempty (Fin hi) := ⟨num _ ⟨Classical.arbitrary _, Classical.arbitrary _, rfl⟩⟩
  have h := C.w321003 (R' := w614606 R (w076362 E) (Fin m)) (R := w614606 (w614606 R' (w076362 E) (Fin hi)) (v929462 E) (Fin m))
    (fun a => ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)) (fun a b hab => ?_) (fun q a b h => ?_) β
  · simpa only [C.w796751 _ w957140, C.w796751 _ w379041, Fintype.card_fin] using h
  · have hc : a.2 = b.2 := (Prod.ext_iff.1 hab).2
    have hx : τ a.2 a.1 = τ a.2 b.1 := (congrArg (fun p => p.1.1) hab).trans (by rw [hc])
    exact Prod.ext (ht _ _ ((hτ ..).1 (w374997 _ hx))) hc
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : a.2 = b.2 := by
      by_cases hq : q = none
      · subst hq
        exact hinj (ht' _ _ h1) (h2 (w764661.2 rfl))
      · exact h3 (w266319.2 hq)
    exact ⟨(hτ a.2 ..).1 (by simpa only [← hc] using h1), fun _ => hc⟩

end v479324
end w357961.v174784.w114273
