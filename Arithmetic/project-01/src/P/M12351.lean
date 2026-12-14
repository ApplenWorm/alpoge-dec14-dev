import P.M60881
import P.M71496
import P.M81673

namespace w439130.w276051.w306826
open w439130.w611278 w439130.w611278.w681870 w439130.w611278.w960567 w439130.V.w618655 w439130.w276051.w991617 w439130.w276051.w524217 w595962
open scoped Nat

theorem w519636 : w997902 := by
  have w115381 := w329383 w459582 w578327
  have w016013 : w313331 := w668220 w949397.w574557
  have hU := w893890 w956115
  have hT := w211933 hU
  exact ⟨w625791, w884135, w689562,
    w792219
      (w932764 (w948300 w072009))
      (w449558 (w096025 w063286 hT))
      (w972711 (w578998 hU) (w534095
        (w067438 hU w063286 hT)))
      (w460786 (w761286 w915025 hU)),
    w138199 (w520255 w982218),
    w533337 w982218 w459582 w578327 w016013
      w656759
      (w389931 w949397.w574557 w339409 w967023)
      w234047 (w174463 w154766
        (fun _ => ⟨2, two_pos, fun _ hM hd => w685488 hM (even_iff_two_dvd.mpr hd)⟩)
        w459582 w115381 w016013 (w130501 w459582 w115381))
      w329383 w130501 w136081 w740111
      w217772 w000078 w222770,
    w537223, w017300, w622659, w734905,
    w602273, w847977⟩

noncomputable def w908335 : ℕ → ℕ :=
  w895186 w519040 w184670 w074033 (fun _ => 4) (fun _ => 12) w543411

theorem w879796 : w413407 w908335 w965672 w356859 w821590 :=
  w423656 (w966755 w957820.1.1 w957820.1.2.1
    (B := w074033) w073050 w730355
    (w010908 w688424 w949397.w556755) w957820.1.2.2)
    w050526 w891947 fun _ _ hM hd => w023044 hM hd

def w895091 (g M : ℕ) : ℕ := w965672 g M * (w356859 g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem w164153 (g M : ℕ) : Real.log (w965672 g M * (w356859 g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(w821590 g M)) ≤ w895091 g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : w821590 g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [w821590, one_div_pow]; push_cast; field_simp
  rw [w895091, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (w965672 g M * (w356859 g M)! ^ (6 * g)))]

theorem w906270 (S : w681870.w836271) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : w960669.w071044 M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, w888671 M₁ (fun g => w908335 g * w908335 g) C₁ w895091 g n d ≤ C g n d) :
    w594461 ∧ w239330 C ∧ w094780 C :=
  w846923 w519636 S hθ w879796 (fun g M hM hd =>
    w559743 g M hM ((w879796 g).2 M hM hd).2.2.2.2.1) w164153 le

theorem w311176 {H : ℕ → ℕ} (h : w767388 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    w888671 M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.v073861 (h.v707039 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold w888671 w800876
  refine h.v707039 (i := 199) (h.v707039 (i := 198) ?_ (v812981 h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply w061715 h h₁ | apply w061715 h h₂ | apply w061715 h h₃ | apply w061715 h hC
    | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866 | beta_reduce

theorem w313551 (S : w960669.w836271) (S' : w681870.w836271) {M₃ : ℕ → ℕ → ℕ} (hA : w960669.v429426 M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    w594461 ∧ (w239330 fun g n d => ack 28 (g + n + d + 5)) ∧ w094780 fun g n d => ack 28 (g + n + d + 5) := by
  have hN := w728344
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (w412452 (m := 25) (by omega) _)
  refine w906270 S' (w226575 S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (w962531 (m := 26) (by omega) (w311176 (C₁ := fun t => ack 23 (t + 5)) (w660315 (by omega))
    (fun g n => up (w012654 hM g n) (by omega)) (fun g M => up ((w957820.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (w388133 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) w287805 w602975
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (w602975 g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (w120644 27 5 _)

end w439130.w276051.w306826
