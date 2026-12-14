module

public import P.M85937

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def w076362 (E : Finset ℝ) : Finset (w992292 E) := {.inl false, .inl true}

def v929462 (E : Finset ℝ) : Finset (w992292 E) := univ.erase (.inl true)

theorem w957140 : .inl false ∈ w076362 E := by simp [w076362]

theorem w379041 : .inl false ∈ v929462 E := by simp [v929462]

theorem w764661 {q : Option (κ × E)} : w915689 q ∈ w076362 E ↔ q = none := by
  cases q <;> simp [w076362, w915689]

theorem w266319 {q : Option (κ × E)} : w915689 q ∈ v929462 E ↔ q ≠ none := by
  cases q <;> simp [v929462, w915689]

namespace v479324
variable (C : v479324 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : w034878 κ E Ω} {R' : w034878 κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem w983495 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.v494687 R' fun i => β i + C.φ.g (w076362 E) * Real.log lo) ≤
      C.v494687 R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : w614606 R univ (Fin m) q (e a) (e b)) : w614606 R' (w076362 E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := w258237.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := w764661.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (w764661.2 rfl))
  have h := C.w321003 e inj key β
  rwa [C.w796751 _ w957140, C.w796751 _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem w135826 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.v494687 R fun i => β i + C.φ.g (w076362 E) * Real.log m) ≤
      C.v494687 R' fun i => β i + C.φ.g (v929462 E) * Real.log m + C.φ.g (w076362 E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨w644953⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, w644953, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : w614606 (w614606 R' (w076362 E) (Fin hi)) (v929462 E) (Fin m) q (e a) (e b)) :
      w614606 R (w076362 E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := w258237.1 h
    obtain ⟨h1, h2⟩ := w258237.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (w764661.2 rfl))
      · exact h3 (w266319.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (w764661.2 rfl))
  have h := C.w321003 e inj key β
  rwa [C.w796751 _ w957140, C.w796751 _ w379041, C.w796751 _ w957140, Fintype.card_fin,
    Fintype.card_fin] at h

end v479324
end w357961.v174784.w114273
