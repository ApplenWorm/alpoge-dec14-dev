import P.M07130
import P.M83381
import P.M62269

namespace w595962

open w807688 w313156 NumberField Height Matrix Module w242173.K

def w253525 : Prop := ∀ g, ∃ (n : ℕ) (K : w870640) (_ : NumberField K) (X : w589644 K) (S : Finset (w793557 K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ w300491 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, w966096 X w) ∧ (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 X w) ∧ w236420 (U := U) t u ∧ w421579 Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem w282865 : w253525 := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := w769606 g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := w143598 K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def w409459 : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → w491250 g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem w990864 (h : w547078) : w409459 := by
  obtain ⟨e, C, he, hC, w290733⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (w562623 e C w290733).2 he hC
  obtain ⟨D, hD, p⟩ := w427358
  have add := Primrec.nat_add.to_comp
  have n : Computable fun x : ℕ × ℕ × ℕ => D (x.1 + M x.1 + x.2.1 + x.2.2) :=
    hD.comp (add.comp (add.comp (add.comp .fst (hM.comp .fst)) (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  let s (g k : ℕ) : ℕ := k.rec 0 fun i r => r + C g i
  have le (g k) : ∀ i < k, C g i ≤ s g k := by
    induction k with
    | zero => exact nofun
    | succ k r =>
      exact fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (r i l).trans le_self_add) fun q => q ▸ le_add_self
  refine ⟨M, _, fun x => D (x.1 + M x.1 + x.2.1 + x.2.2) * s x.1 (D (x.1 + M x.1 + x.2.1 + x.2.2) + 1), hM, n,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 0)
      (add.comp (Computable.snd.comp .snd) (hC.comp (Computable.fst.comp .fst)
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h g
  exact ⟨a, b, fun d k z => p g _ d k _ _ a b z c fun i l => le g _ i (Nat.lt_succ_of_le l)⟩

end w595962
