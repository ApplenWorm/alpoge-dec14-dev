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

theorem v349236.move {x : w142571 w656522} (hx : v349236 I E x) {g : Equiv.Perm (v257026 w656522)}
    (hg : Renaming g I) :
    v349236 I E (x.move g) :=
  w459963 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem w414821 {φ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → w681105 φ s' I j ≤ w681105 φ s I j + c) :
    w926334 φ s' I j L ≤ w926334 φ s I j L + Fintype.card ρ * c := by
  unfold w926334
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [w681105] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem w074655 {φ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → w681105 φ s' I j = w681105 φ s I j) :
    w926334 φ s' I j L = w926334 φ s I j L := by
  unfold w926334
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem w136549 [Nonempty ρ] (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (j : ℕ) (L : ℝ) :
    w681105 φ s I j =
    w926334 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + w156585 I j) := by
  rw [w926334, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : w928997 F I E)

private theorem w928997.w531349 [IsEmpty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    Φ.q s = 0 :=
  w138062 (Φ.w168369 hs) tendsto_const_nhds (.of_forall fun _ => by simp [w926334])

private theorem w928997.w664754 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
    (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.v078602 s') = Φ.q s + Φ.q s' := by
  have hss := w772941 hs hs'
  rcases h with hρ | hρ
  · have w573381 : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.w531349 hs, zero_add]
    refine w138062 (Φ.w168369 hss) (Φ.w168369 hs') ?_
    filter_upwards [w166800 #I] with p hp
    refine w074655 (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← w471247 _ s (w204835 hs') hp.2, ← w573381]
    rfl
  · have w573381 : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.w531349 hs', add_zero]
    refine w138062 (Φ.w168369 hss) (Φ.w168369 hs) ?_
    filter_upwards [w166800 #I] with p hp
    refine w074655 (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← w455326 _ s' (w204835 hs) hp.2, ← w573381]
    rfl

end aux

namespace w928997
variable (Φ : w928997 F I E)

theorem w831427 : w676393 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' w573381 hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.w531349 hs', Φ.w531349 hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := w234208 Φ (w497772 hs)
  refine w756201 (Φ.w168369 hs') (Φ.w168369 hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [w166800 #I] with n hp
  have := w414821 (L := n.1) hc fun _ =>
    w230811 (Φ.Φ n) p q w573381 hq (w204835 hs) (w204835 hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem w306512 : w152417 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine w756201 (Φ.w168369 (w772941 hs hs')) (Φ.w168369 hb) 0 0 ?_
  filter_upwards [w166800 #I] with p hp
  have := w414821 (c := 0) (L := p.1) rfl fun _ =>
    (w890700 (Φ.Φ p) s u s' (w204835 (w772941 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem w841094 : w951687 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.w809305 (w142571.move g)).v225906 (v349236 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine w138062 (Φ.w168369 (w772941 hm hs')) (Φ.w168369 (w772941 hs hs')) ?_
  filter_upwards [w166800 #I] with p hp
  refine w074655 rfl fun hn => w457753 _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (w204835 hs), .inr (w204835 hs')]

theorem w011492 : w807630 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.w664754 hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with w694965 | w694965
  · exact (Φ.w664754 hs hs' (.inr w694965)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := w901393 Φ (w497772 hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine w756201 (Φ.w168369 (w772941 hs hs'))
    ((Φ.w168369 hs).add (Φ.w168369 hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [w166800 #I, hK, hK', w657560.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨w406982, w094850⟩ := hC p hp.1
  have w354342 :=
    w667810 (Φ.Φ p) (w204835 hs) (w204835 hs') hp.2 (hL.trans_le w406982)
  rw [w136549 _ s _ p.1, w136549 _ s' _ p.1] at w354342
  have key := w796613 hL w406982 hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) w354342
  dsimp only [w681105] at key
  rw [w926334, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 w094850)]

theorem w099710 : w306711 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.w011492 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.w664754 hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := w901393 Φ (w497772 hs)
  refine w756201 ((Φ.w168369 hs).const_mul 2) (Φ.w168369 (w772941 hs hs)) 0 0 ?_
  filter_upwards [w166800 #I] with p hp
  have hd := w238087 (Φ.Φ p) (w204835 hs) hp.2
  rw [w792943 Φ hp.1] at hd
  dsimp only [w681105] at hd
  rw [w926334, w926334, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem w295186 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : w935700 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine w138062 (Φ.w168369 hs') (Φ.w168369 hs) ?_
  filter_upwards [w166800 #I] with p hp
  refine w074655 rfl fun _ => w463724 _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (w204835 hs) (w204835 hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end w928997
end w357961.v174784
