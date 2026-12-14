module

public import P.M30288
import P.M76029
import P.M46504

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w621117 w114273
variable {F : Flat} {I : Finset w656522} {E : Finset ℝ}

theorem v349236.move {x : w142571 w656522} (hx : v349236 I E x) {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) :
    v349236 I E (x.move g) := w459963 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem w414821 {φ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → w681105 φ s' I j ≤ w681105 φ s I j + c) :
    w926334 φ s' I j L ≤ w926334 φ s I j L + Fintype.card ρ * c := by
  rw [w926334, w926334, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem w074655 {φ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → w681105 φ s' I j = w681105 φ s I j) :
    w926334 φ s' I j L = w926334 φ s I j L := by
  rw [w926334, w926334, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem w136549 [Nonempty ρ] (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (j : ℕ) (L : ℝ) : w681105 φ s I j =
    w926334 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + w156585 I j) := by
  rw [w926334, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : w928997 F I E)

private theorem w928997.w531349 [IsEmpty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : Φ.q s = 0 :=
  w138062 (Φ.w168369 hs) tendsto_const_nhds (.of_forall fun _ => by simp [w926334])

private theorem w928997.w664754 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.v078602 s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.w531349 hs, zero_add]
    refine w138062 (Φ.w168369 (w772941 hs hs')) (Φ.w168369 hs')
      ((w166800 #I).mono fun p hp => w074655 (by simp) fun _ => ?_)
    rw [← w471247 _ s (w204835 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.w531349 hs', add_zero]
    refine w138062 (Φ.w168369 (w772941 hs hs')) (Φ.w168369 hs)
      ((w166800 #I).mono fun p hp => w074655 (by simp) fun _ => ?_)
    rw [← w455326 _ s' (w204835 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace w928997
variable (Φ : w928997 F I E)

theorem w831427 : w676393 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' w573381 hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.w531349 hs').trans (Φ.w531349 hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := w234208 Φ (w497772 hs)
  refine w756201 (Φ.w168369 hs') (Φ.w168369 hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((w166800 #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine w414821 hc fun _ => (w230811 _ p q w573381 hq (w204835 hs) (w204835 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem w306512 : w152417 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := w772941 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.w168369 hsum) (Φ.w168369 hu)
    (((w166800 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using w414821 (c := 0) rfl fun _ =>
    (w890700 (Φ.Φ p) s u s' (w204835 hsum) hp.2).trans_eq (add_zero _).symm

theorem w841094 : w951687 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.w809305 (w142571.move g)).v225906 (v349236 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine w138062 (Φ.w168369 (w772941 hm hs')) (Φ.w168369 (w772941 hs hs'))
    ((w166800 #I).mono fun p hp => w074655 rfl fun hρ => w457753 _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (w204835 hs), .inr (w204835 hs')]

theorem w011492 : w807630 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.w664754 hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := w901393 Φ (w497772 hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine w756201 (Φ.w168369 (w772941 hs hs')) ((Φ.w168369 hs).add (Φ.w168369 hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [w166800 #I, hK, hK', w657560.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have w262360 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := w667810 (Φ.Φ p) (w204835 hs) (w204835 hs') hp.2 (w262360.trans_le hG)
  rw [w136549 _ s _ p.1, w136549 _ s' _ p.1] at h
  have h3 := w796613 w262360 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [w926334, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem w099710 : w306711 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.w011492 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.w664754 hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := w901393 Φ (w497772 hs)
  refine le_of_tendsto_of_tendsto ((Φ.w168369 hs).const_mul 2) (Φ.w168369 (w772941 hs hs))
    (((w166800 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := w238087 (Φ.Φ p) (w204835 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [w681105, w681105, w792943 Φ hp.1] at h
  simp only [w926334, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem w295186 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : w935700 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact w138062 (Φ.w168369 hs') (Φ.w168369 hs) ((w166800 #I).mono fun p hp =>
    w074655 rfl fun _ => w463724 _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (w204835 hs)
      (w204835 hs') hp.2)

end w928997
end w357961.v174784
