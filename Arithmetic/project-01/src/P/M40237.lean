import P.M60607
import P.M86570
import P.M71849

namespace w595962.v240081

open w242173.K w974679 w313156 MvPolynomial NumberField Height Module

namespace w045056

structure v347552 (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → w529675 (Fin g) N → L
  w499241 : w421579 Ω
  w799957 : ∀ j, v760179 i (y j) (v779970 N Ω (j • a))
  w410223 : w304857 N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem v347552.w712243 (o : v347552 g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (w529675 (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < v880516 g N m, eval (v779970 N o.Ω (j • o.a)) Q = 0) (x) : eval (v779970 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.w410223 Q n (hn.trans hm) hQ ((w960212 o.w499241 hN id hQ).w977400 o.w499241 hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem v347552.w492769 (o : v347552 g N D L) : v779970 N o.Ω ((0 : ℕ) • o.a) = w071700 N o.Ω :=
  _root_.funext fun b => by simp [w791820 o.w499241, v159054, w313575, w561525.w287139, w071700]

theorem v347552.w198917 (o : v347552 g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    w304857 N m o.Ω fun j : Fin (v880516 g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.w712243 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem w055107 [NumberField L] {y : ℕ → w529675 (Fin g) N → L} {η : ℝ} (h : w164741 y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem v347552.w019347 [NumberField L] (o : v347552 g N D L) {η : ℝ} (h : w164741 o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := w816176 o.w499241 N₀ hN (o.w799957 n) (mul_smul 2 n o.a ▸ o.w799957 (2 * n))
    (zero_smul ℕ o.a ▸ o.w799957 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem v347552.w492728 [NumberField L] (o : v347552 g N D L) {η : ℝ} (h : w164741 o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := w055107 h
  refine (o.w019347 h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem v347552.w070356 [NumberField L] (o : v347552 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + w166684 (3 ^ (H + d)) ≤ D) :
    ∃ j < v880516 g N (1 + w166684 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := w881394 (w227343 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := w920457 o.w499241 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.w712243 hN N₀ hom.rename_isHomogeneous (m := 1 + w166684 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.w799957 j
  obtain ⟨l, hl, l₀, root⟩ := w474886 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((w747388 (o.y j) (f u) (f none)).trans
      (hB ▸ w741426 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem v347552.v860029 [NumberField L] {c : ℕ} (o : v347552 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + w166684 (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : w164741 o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ w590192 g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.w070356 g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.w492728 k N₀ hN hd ⟨j, hj⟩
  have w009972 := w055107 k
  unfold w590192
  generalize v880516 g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem v347552.w603475 [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, w719683 k (e k) (C k))
    (w464261 : w545929 g N (w149822 g N)) (N₀ : N ≠ 0) (hN : Even N) (o : v347552 g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => w820816 (e k) g N (w971962 g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : w164741 o.y η) : logHeight (o.y 0) ≤ w336552 e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (w552354 g N (w971962 g N d))) := (w312143 (C k) hn.le).trans
    (w312143 (fun k => ((List.range (bound (e k) (w552354 g N (w971962 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := w312143 (fun k => w820816 (e k) g N (w971962 g N d)) hk
  have hr : w971962 g N d = d * (w315285 g N + w436066 d) + 1 := rfl
  unfold w336552
  generalize (List.map (fun k => w820816 (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize w971962 g N d = r at hS hW hr ⊢
  generalize w149822 g N = c at w464261 ⊢
  have w009972 := w055107 k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.w492728 k N₀ hN hd (m := v880516 g N W)
  obtain ⟨F, _, _, f, x, hF, w739387, hx⟩ := w824500 hd (by positivity) low
  generalize w436066 d = A at w739387 hr
  have rep (j) : v760179 (o.i.comp f) (x j) (v779970 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, w568087, q⟩ := o.w799957 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero w568087 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.w198917 hN N₀ (hW hF) hD).w908409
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

end w045056

theorem w339156 : w045056 := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four w976298 hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : w045056.v347552 g N (w632187 e C g N d) L := ⟨Ω, a, i, y, w976298, hy, T⟩
  have zero := o.w603475 (fun t _ => h t) (w703340 hN four) N₀ even
    (by unfold w632187; exact Nat.le_add_right _ _) hd k
  refine ⟨o.v860029 g₀ N₀ even (by unfold w632187; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.w019347 k N₀ even j).trans ?_
  gcongr

end w595962.v240081
