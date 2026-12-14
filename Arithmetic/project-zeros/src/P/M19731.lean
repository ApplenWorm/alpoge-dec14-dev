module

public import P.M34784
public import P.M31606
public import P.M44890
public import P.M94009
public import P.M49100

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w743571

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098 w920300.v468098.v811615 w920300.v468098.w784141

open Classical

variable {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem w068729 {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, w670618⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem w193249 {h₀ : ℕ} (hN : v037641 h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (w021946 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    w079898 h₀ (w934859 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      w189047.w225257 (fun k => w881689 η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.mp l.isLt
  have w112801 := w489885 hN hl
  rw [w471559 hN.h_pos] at w112801
  funext j k
  have key := w068729
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (w112801.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := w112801.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : w881689 η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (l : ℕ) ν k).card := by
    unfold w881689
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < w881689 η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← w471559 hN.h_pos] at e
  simp only [w079898, w934859, w189047.w225257]
  exact if_congr e rfl rfl

end w920300.v468098.w167928.w743571
