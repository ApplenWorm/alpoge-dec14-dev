import P.M04686
import P.M64853
import P.M73194
import P.M04293
import P.M65116
import P.M60084

namespace w595962

open w242173.K w974679 w313156 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem w658447 (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : w867674 g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := w881394 (w227343 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨v880516 g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := w920457 o.w499241 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.w712243 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.w799957 j
  obtain ⟨l, hl, l₀, root⟩ := w474886 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((w747388 (o.y j) (f u) (f none)).trans
      (hB ▸ w741426 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem w256535 (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : w129367 g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, v741303 g N d c P := by
  obtain ⟨m, hm⟩ := w658447 g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have w009972 := k.v479103
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.w019347 N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : w867674 g N L)

theorem w867674.w492769 : v779970 N o.Ω ((0 : ℕ) • o.a) = w071700 N o.Ω := _root_.funext fun b => by
  simp [w791820 o.w499241, v159054, w313575, w561525.w287139, w071700]

theorem w867674.w410223 (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    w304857 N k o.Ω fun j : Fin (v880516 g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.w712243 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem w867674.w914227.w492728 [NumberField L] {η : ℝ} (h : o.w914227 η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.v479103
  refine (h.w019347 N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem w690460 (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (w312143 (C k) hn.le).trans
    (w312143 (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem w973987 (h : v878938) (w464261 : w545929 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, w129367 g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := w690460 d (fun _ => bound e (w552354 g N (w315285 g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, v880516 g N (w820816 e g N (w315285 g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨w315285 g N * m ^ 2 + (w315285 g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have w009972 := k.v479103
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.w410223 hN N₀ le_rfl).w908409 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) w464261 o.w499241
    N₀ hN (fun j => o.w799957 j) (by positivity) (k.w492728 N₀ hN hd) (o.w492769 ▸ o.w799957 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize w315285 g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem w074573 (h : w402570) (w464261 : w545929 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, w129367 g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := w578340 d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (w315285 g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := w690460 d (fun k => bound (e k) (w552354 g N r)) C
  obtain ⟨W, hW⟩ := w690460 d (fun _ => 1) fun k _ => w820816 (e k) g N r
  refine ⟨r * (v880516 g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have w009972 := k.v479103
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.w492728 N₀ hN hd (m := v880516 g N W)
  obtain ⟨F, _, _, f, x, hF, w739387, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : v760179 (o.i.comp f) (x j) (v779970 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, w568087, q⟩ := o.w799957 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero w568087 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.w410223 hN N₀ (hW _ hF 0 one_pos)).w908409
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add w739387 (Nat.cast_le.2 (hS _ hF n hn))) w464261 o.w499241 N₀ hN rep (by positivity)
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

theorem w234097 : w339496 := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := w464261
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (w074573 h (hc g N hN four) N₀ even d).elim fun _ k =>
    w256535 g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := w973987 h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => w256535 g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end w595962
