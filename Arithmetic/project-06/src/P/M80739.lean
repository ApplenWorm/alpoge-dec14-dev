module

public import P.M67552

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {J w613442 Kg : Type} [Fintype J] [Fintype w613442] [Fintype Kg]

def w154686 {L : Type} (c : J × ((Bool ⊕ w613442) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ w613442) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma w492865 {σ : ℕ} (w513829 : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Fin η → F,
    w523590 (η * (10 ^ 8 * card J * (card w613442 + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
      (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, w987486 w051011 fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, w917848, hcol⟩ := ih
    obtain ⟨bit, w799183, w473831⟩ := v189190 (w613442 := w613442) (Kg := Kg ⊕ Fin η) w513829
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (w154686 c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine w987486 (w550935 (w782360 (w609473 w917848 (Sum.map id fun p => (p.1, p.2.succ))) (w609473 w799183 (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => w279204 ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ w613442) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          w154686 (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨w747348, w583709⟩ := w473831 (w154686 c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨w747348 i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := w583709 (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [w154686, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma w857892 {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end w357961.v810778.v335278
