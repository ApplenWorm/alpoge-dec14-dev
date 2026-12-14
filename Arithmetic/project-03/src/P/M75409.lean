import P.M13202
import P.M15994

namespace w439130.w276051.w395789
open w439130.w611278 w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w960567 w439130.V.w618655 w439130.w276051.w991617 w439130.w276051.w524217
open w439130.w276051.w306826 w595962
open scoped Nat

noncomputable def v538031 (g n : ℕ) : ℕ :=
  8 * w247265 w823079 (8 * g) n * (w908335 (8 * g) * w908335 (8 * g))

theorem w124439 (g n : ℕ) : 0 < v538031 g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (w937206 _ n).1) (Nat.mul_pos (w879796 _).1 (w879796 _).1)

theorem w514517 : w015503 (fun g => w908335 g * w908335 g) fun g M => w895091 g M :=
  (w883546 (w510991 w519636.w290733 w519636.w265628 w519636.form w026205 w736774
    (w229457 w519636.w290733 w026205) (w796598 w519636.w389273 (w052883 w026205)))
    w031874 w898377 _ _ _ _ _ w879796 (fun g => (w879796 g).1) fun g M hM hd =>
      w559743 g M hM ((w879796 g).2 M hM hd).2.2.2.2.1).mono w164153

theorem w230112 {H : ℕ → ℕ} (h : w767388 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    w071934 R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.v073861 (h.v707039 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply two hM | apply w061715 h h₁
      | apply w061715 h h₂ | apply w061715 h h₃ | apply h.v904578
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.v707039 (i := 31) (h.v707039 (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : w814108.w032286 (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold w814108.w032286
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
      | apply h.v049081 | apply h.v435866
  unfold w071934 w814108.w540565
  generalize w814108.w032286 (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply two hN | apply two hδ
    | apply w061715 h hC | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w448790 (g n d : ℕ) : w071934 v538031 (fun t => ack 23 (t + 5)) g n d +
    w895091 (8 * g) (v538031 g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := w728344
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (w412452 (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (w962531 (m := 26) (by omega) (w230112 (C₁ := fun t => ack 23 (t + 5)) (w660315 (by omega))
    (fun g n => up (w012654 w996777 g n) (by omega))
    (fun g M => up ((w957820.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (w388133 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) w287805 w602975
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (w602975 g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (w120644 27 5 _)

theorem w097822 : w812175 ∧ w788153 ∧ w732170 :=
  ⟨w510211 w913107.2 w913107.1 w550989
      w656759, w502653 w913107.2 w550989,
    w495855 (w030716 w913107.1 w550989
      w656759) w510725 w199903 w154766
      w831660 w819650⟩

end w439130.w276051.w395789
