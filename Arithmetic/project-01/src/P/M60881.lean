import P.M41807
import P.M98374
import P.M18308
import P.M47933
import P.M59062
import P.M26454
import P.M81183
import P.M08154
import P.M10893
import P.M87741

namespace w439130.w276051.w306826
open w439130.w611278 w439130.w611278.w960669 w439130.w611278.w808686 w439130.V.w618655 w439130.V.w214750 w439130.w276051.w991617 w439130.w276051.w524217 w595962

theorem w900544 {e e' : ℕ → ℕ} (h : w291154 e e) (le : ∀ g, e g ≤ e' g) : w291154 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem w902838 {K : ℕ → ℕ} (h : w767388 K) (g : ℕ) : V.w121505.w642877 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.v904578 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.w001703 g))
    (by omega)) (h.v049081 (h.v707039 (h.w016201 2 g) (w574652 h (by omega) le_rfl))
      (w574652 h (by omega) (by omega)))
  h.up (h.w089393 (h.w089393 (h.w089393 (h.w089393 (h.w089393 a))))) (by omega)

theorem w079210 {K : ℕ → ℕ} (h : w767388 K) : w855058 (w126701 K) w104254 := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.w059522 i fun _ => le_rfl
  v262029.w374723.w410618.w197519 v262029.w374723.w410618.w458826 V.v878938.w448752 _ _
    (h.w059522 2 fun b => (h.w111181 (by norm_num) b).trans (hG b))
    (v879065.w686724 _ _ (L 1) (w140429 _ _ (L 0)) (w900544 V.w121505.w293031.1 (w902838 h)))
    (w798481.w441173 _ _ (L 1)) (w798481.w044061 _ _ (L 1))

theorem w412452 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := w660315 hm
  w962531 hm (w061715 h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.v707039 (h.w016201 2 t) (w574652 h (by omega) le_rfl))) (by omega)

theorem w760011 : w652623 (ack 13)^[5] := by
  have h := w660315 (show 4 ≤ 12 by omega)
  have w353121 : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → w584747 (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (w061715 h (fun t => (hF t).trans (w742274 hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨w660315 (by omega), fun G hG => w079210 h G fun b =>
    (w258389 (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (w316763 b).trans (w742274 (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact w962531 (by omega) (w115045 h (w353121 _ (by omega) w200403)
      (w353121 _ (by omega) w316763)
      (w353121 _ (by omega) (w258389 (m := 11) (by omega) (w258389 (by omega) w316763)))
      (w353121 _ (by omega) w316763) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact w962531 (by omega) (w273530 h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.v707039 (h.up (le (by omega)) (by omega)) (w574652 h (by omega) le_rfl))) (by omega)
  · exact w962531 (by omega) (w691272 h (fun _ _ _ hx hy => h.up (w034432 h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem w115589 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    w126701^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact w258389 (m := m + i) (by omega) ih b

theorem w226575 (S : w960669.w836271) {M₃ : ℕ → ℕ → ℕ}
    (hA : v429426 M₃) : w071044 (w247265 M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := w050965 w760011 S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (w115589 (m := 16) (by omega) (w115589 (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (w120644 22 5 _)

theorem w178679 {H : ℕ → ℕ} (h : w767388 H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    w247265 M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.v073861 (h.v707039 hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (w574652 h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold w247265 w960669.w844262 w368497 w194281
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply m
    | apply w715634 h | apply w240246 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w012654 {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    w247265 M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (w962531 (m := 7) (by omega) (w178679 (w660315 (by omega))
    (fun g n => (hM g n).trans (w412452 (m := 6) (by omega) _)) g n) (by omega)).trans (w120644 8 5 _)

end w439130.w276051.w306826
