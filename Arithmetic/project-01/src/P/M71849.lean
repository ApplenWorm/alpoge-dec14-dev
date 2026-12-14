import P.M11219
import P.M68729
import P.M60920
import P.M44555

namespace w595962

open w242173.K w974679 w313156 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem w867674.w070356 {L : Type} [Field L] [NumberField L] (o : w867674 g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < v880516 g N (1 + w166684 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := w881394 (w227343 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := w920457 o.w499241 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.w712243 hN N₀ hom.rename_isHomogeneous (k := 1 + w166684 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.w799957 j
  obtain ⟨l, hl, l₀, root⟩ := w474886 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((w747388 (o.y j) (f u) (f none)).trans
      (hB ▸ w741426 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem w129367.v860029 (h : w129367 g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    v741303 g N d (w590192 g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.w070356 g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.w492728 N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have w009972 := k.v479103
  unfold w590192
  generalize v880516 g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem w096831 {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, w719683 k (e k) (C k))
    (w464261 : w545929 g N (w149822 g N)) (N₀ : N ≠ 0) (hN : Even N) : w129367 g N d (w336552 e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (w552354 g N (w971962 g N d))) := (w312143 (C k) hn.le).trans
    (w312143 (fun k => ((List.range (bound (e k) (w552354 g N (w971962 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := w312143 (fun k => w820816 (e k) g N (w971962 g N d)) hk
  have hr : w971962 g N d = d * (w315285 g N + w436066 d) + 1 := rfl
  unfold w336552
  generalize (List.map (fun k => w820816 (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize w971962 g N d = r at hS hW hr ⊢
  generalize w149822 g N = c at w464261 ⊢
  have w009972 := k.v479103
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.w492728 N₀ hN hd (m := v880516 g N W)
  obtain ⟨F, _, _, f, x, hF, w739387, hx⟩ := w824500 hd (by positivity) low
  generalize w436066 d = A at w739387 hr
  have rep (j) : v760179 (o.i.comp f) (x j) (v779970 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, w568087, q⟩ := o.w799957 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero w568087 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.w410223 hN N₀ (hW hF)).w908409
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add w739387 (Nat.cast_le.2 (hS hF hn))) w464261 o.w499241 N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.w492769 ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (v880516 g N W) = m at this ⊢
  generalize w315285 g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

theorem w503838 : w712658 := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, w719683 k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (w096831 h (w703340 hN four) N₀ even).v860029 g₀ N₀ even
    exact ⟨main d, fun w376869 h => (main _ (.trans (by decide) w376869) h).w023062 N₀ w376869 rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨w314518 .fst hN he hC hd, w589040 .fst hN he hC hd⟩

end w595962
