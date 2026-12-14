import P.M01878
import P.M64447
import P.M83392
import P.M12325

namespace w439130.w276051.w524217

open w439130.w611278 w439130.w611278.w808686 w439130.w611278.v281166 w439130.V.w618655 w439130.w276051.w991617 w595962
open w439130.w364882 (w832872 w236790)

variable {m m' c b x : ℕ}

theorem w742274 (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem w660315 (hm : 4 ≤ m) : w767388 (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (w236790 b).trans (w742274 hm 5 b)⟩

theorem w962531 (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := w660315 hm
  hx.trans ((h.w519721 (h.up (hc.trans (h.w001703 b)) (by omega))).trans
    (w258389 hm (fun _ => le_rfl) b))

theorem w200403 (k : ℕ) : E.w858269 k ≤ (ack 5)^[5] k := by
  have h := w660315 (le_refl 4)
  have small : E.w980052.w098372 0 (k + 20) 0 k :=
    E.w980052.w397003 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.w858269 k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.w980052.w448740 (by omega) small) (w956406 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.v707039 (h.w016201 2 k) (w574652 h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine w962531 le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact w061715 h h₃ h₂

theorem w316763 (t : ℕ) : w832872 t ≤ (ack 10)^[5] t := w069405 w236790 6 t

theorem w137114 (t : ℕ) : w610434 (w575119 w355307) t ≤ (ack 14)^[5] t := by
  have h := w660315 (show 4 ≤ 10 by omega)
  have base : ∀ b, w832872 b + ∑ j ∈ Finset.range (b + 1), w575119 w355307 j ≤ (ack 11)^[5] b :=
    fun b => w962531 (by omega) (h.v707039 (h.up (i := 1) (w316763 b) (by omega))
      (v812981 h (n := 2 + 1) 4992 (h.v707039 (h.w016201 2 b) (w574652 h (by omega) le_rfl)) fun _ hi =>
        w691272 h (fun _ _ _ hx hy => h.up (w034432 h hx hy) (by omega)) hi)) (by omega)
  have h₁ := w258389 (by omega) base
  have h₂ := w258389 (by omega) h₁
  have h₃ := w258389 (by omega) h₂ t
  rwa [w610434, Function.iterate_succ_apply' w126701, Function.iterate_succ_apply' w126701, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : w767388 H)
include h

theorem w675191 (hS : w584747 H b 4 S) (hB : w584747 H b 1 E.w858269) (hG : w584747 H b 1 G) (hG₁ : w584747 H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w666294 S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold w666294
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply w521158 h | apply w273530 h
    | apply w422686 h | apply w953353 h | apply w115045 h
    | apply h.v707039 | apply h.v904578

theorem w710220 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : w047943 x y ≤ H^[n + 604] b := by
  unfold w047943 w844262
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega)
    | apply w394722 h | apply w715634 h | apply w240246 h | apply h.v707039 | apply h.v904578

end

theorem w928706 (g n : ℕ) : w047943 g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (w962531 le_rfl (w710220 (w660315 le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (w120644 5 5 _)

theorem w706366 (g n M d : ℕ) : w067644 g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := w660315 (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (w962531 (by omega) (w675191 h (fun _ _ hx => ?_)
    (w061715 h fun t => (w200403 t).trans (w742274 (by omega) 5 t))
    (w061715 h fun t => (w316763 t).trans (w742274 (by omega) 5 t))
    (w061715 h fun t => (w258389 (m := 11) (by omega) (w258389 (by omega) w316763) t).trans
      (w742274 (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (w120644 15 5 _)
  exact h.v904578 (w574652 h (by omega) (by omega)) (h.up (w061715 h w137114 hx) (by omega))

theorem w408725 : Computable₂ w047943 :=
  w469977 w436652 (.const 4) w668696

theorem w070386 : w316655 w047943 fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(w849657 g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((w849657 g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (w706366 g n M d)))⟩

end w439130.w276051.w524217
