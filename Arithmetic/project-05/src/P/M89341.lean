import P.M61362

namespace w439130.w440548
open MvPolynomial

variable {L ι G : Type} [Field L]

structure w462873 (Has : G → (ι → L) → Prop) : Prop where
  ne_zero : ∀ {P x}, Has P x → x ≠ 0
  smul : ∀ {P x} {t : L}, Has P x → t ≠ 0 → Has P (t • x)
  w928753 : ∀ {P x y}, Has P x → Has P y → ∃ t : L, y = t • x
  ext : ∀ {P Q x}, Has P x → Has Q x → P = Q
  cover : ∀ P, ∃ x, Has P x

def w926730 {κ : Type} (Has : G → (ι → L) → Prop) (V : Set G) (φ : G → G) (u : κ → ι → MvPolynomial ι L) : Prop :=
  ∀ Q ∈ V, ∀ y, Has Q y → (∃ j l, eval y (u j l) ≠ 0) ∧ ∀ j l, eval y (u j l) ≠ 0 → Has (φ Q) fun l => eval y (u j l)

def v604456 (Has : G → (ι → L) → Prop) (e : ℕ) (S : Set G) : Prop :=
  ∀ a, a ≠ 0 → (¬ ∃ b ∈ S, Has b a) →
    ∃ p : MvPolynomial ι L, p.totalDegree ≤ e ∧ eval a p ≠ 0 ∧ ∀ z, (∃ b ∈ S, Has b z) → eval z p = 0

variable {Has : G → (ι → L) → Prop} {κ κ' : Type} {V : Set G} {σ : κ → MvPolynomial ι L} {g : ℕ}

theorem v604456.w382262 [Infinite L] (c : w462873 Has) {e e' : ℕ} {S : Set G} (h : v604456 Has e S)
    (le : e ≤ e') : ∃ (μ : Type) (τ : μ → MvPolynomial ι L), (∀ i, ∃ d, (τ i).IsHomogeneous d) ∧
      (∀ i, (τ i).totalDegree ≤ e') ∧ ∀ y, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, Has b y) :=
  w340495 (Z := {y | ∃ b ∈ S, Has b y}) (fun _ ⟨b, hb, hz⟩ _ ht => ⟨b, hb, c.smul hz ht⟩) fun a ha out =>
    (h a ha out).imp fun _ hp => ⟨hp.1.trans le, hp.2⟩

theorem v604456.v499985 [Infinite L] (c : w462873 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y)) {φ : G → G} {u : κ' → ι → MvPolynomial ι L}
    (hu : ∀ j l, (u j l).totalDegree ≤ g) (given : w926730 Has V φ u) {e : ℕ} (pos : 0 < e) {S : Set G}
    (h : v604456 Has e S) (ne : S.Nonempty) : v604456 Has (e * g) {Q | Q ∈ V ∧ φ Q ∈ S} := by
  intro a ha out
  by_cases on : ∀ i, eval a (σ i) = 0
  · obtain ⟨Q, hQ, w994966⟩ := (cut a ha).1 on
    obtain ⟨⟨j, l, hl⟩, all⟩ := given Q hQ a w994966
    have w573381 := all j l hl
    obtain ⟨p, dp, w951349, zero⟩ := h _ (c.ne_zero w573381) fun ⟨b, hb, hb'⟩ => out ⟨Q, ⟨hQ, c.ext hb' w573381 ▸ hb⟩, w994966⟩
    refine ⟨aeval (u j) p, (w302445 p _ (hu j)).trans (Nat.mul_le_mul_right _ dp), ?_, ?_⟩
    · rw [w363425]
      exact w951349
    rintro z ⟨R, ⟨hR, mem⟩, hz⟩
    rw [w363425]
    change eval _ p = 0
    by_cases some : ∃ l, eval z (u j l) ≠ 0
    · obtain ⟨l, hl⟩ := some
      exact zero _ ⟨_, mem, (given R hR z hz).2 j l hl⟩
    · obtain ⟨b, hb⟩ := ne
      obtain ⟨x, hx⟩ := c.cover b
      have := w291725 (fun t ht => zero _ ⟨b, hb, c.smul hx ht⟩) 0
      rw [homogeneousComponent_zero, eval_C] at this
      rw [show (fun l => eval z (u j l)) = 0 from funext fun l => not_not.1 (not_exists.1 some l), eval_zero]
      exact this
  · obtain ⟨i, hi⟩ := not_forall.1 on
    exact ⟨σ i, (deg i).trans (Nat.le_mul_of_pos_left _ pos), hi, fun z ⟨R, hR, hz⟩ =>
      (cut z (c.ne_zero hz)).2 ⟨R, hR.1, hz⟩ i⟩

variable [CharZero L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype κ']

theorem w471003 (c : w462873 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y)) {φ : G → G} {u : κ' → ι → MvPolynomial ι L}
    (hu : ∀ j l, (u j l).totalDegree ≤ g) (given : w926730 Has V φ u) :
    v604456 Has (w894293 (Fintype.card ι) (g + 1)) (φ '' V) := by
  classical
  intro a₀ ha out
  let f : κ × ι ⊕ κ' × ι × ι → ι → MvPolynomial ι L := Sum.elim (fun k l => if l = k.2 then σ k.1 else 0)
    fun k l => (if l = k.2.1 then u k.1 k.2.2 else 0) - if l = k.2.2 then u k.1 k.2.1 else 0
  have left (a y : ι → L) (i : κ) (b : ι) : eval y (∑ l, a l • f (.inl (i, b)) l) = a b * eval y (σ i) := by
    simp [f, smul_eval]
  have right (a y : ι → L) (j : κ') (b b' : ι) :
      eval y (∑ l, a l • f (.inr (j, b, b')) l) = a b * eval y (u j b') - a b' * eval y (u j b) := by
    simp [f, smul_sub, Finset.sum_sub_distrib, smul_eval]
  have ite (p : MvPolynomial ι L) (hp : p.totalDegree ≤ g) (l b : ι) : (if l = b then p else 0).totalDegree ≤ g := by
    split_ifs
    exacts [hp, by simp]
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  obtain ⟨p, dp, w951349, zero⟩ := w129928 f (g := g) (by
    rintro (k | k) l
    · exact ite _ (deg _) _ _
    · exact (totalDegree_sub _ _).trans (max_le (ite _ (hu _ _) _ _) (ite _ (hu _ _) _ _))) a₀ (fun y hy => by
    by_contra ne
    obtain ⟨Q, hQ, w994966⟩ := (cut y ne).1 fun i => (mul_eq_zero.1 ((left a₀ y i b).symm.trans (hy _))).resolve_left hb
    obtain ⟨⟨j, l, hl⟩, all⟩ := given Q hQ y w994966
    have minor (b' : ι) : a₀ b' * eval y (u j l) = a₀ l * eval y (u j b') :=
      sub_eq_zero.1 ((right a₀ y j b' l).symm.trans (hy _))
    have w789970 : a₀ l ≠ 0 := fun h => mul_ne_zero hb hl (by rw [minor b, h, zero_mul])
    refine out ⟨φ Q, ⟨Q, hQ, rfl⟩, ?_⟩
    have := c.smul (all j l hl) (div_ne_zero w789970 hl)
    convert this using 1
    funext b'
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← minor, mul_div_cancel_right₀ _ hl])
  refine ⟨p, dp, w951349, ?_⟩
  rintro z ⟨_, ⟨Q, hQ, rfl⟩, hz⟩
  obtain ⟨y, hy⟩ := c.cover Q
  refine zero z y (c.ne_zero hy) fun t ht => ?_
  have w994966 := c.smul hy ht
  rintro (⟨i, b⟩ | ⟨j, b, b'⟩)
  · rw [left, (cut _ (c.ne_zero w994966)).2 ⟨Q, hQ, w994966⟩ i, mul_zero]
  · rw [right]
    by_cases some : ∃ l, eval (t • y) (u j l) ≠ 0
    · obtain ⟨l, hl⟩ := some
      obtain ⟨s, hs⟩ := c.w928753 hz ((given Q hQ _ w994966).2 j l hl)
      rw [congrFun hs b, congrFun hs b', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [not_not.1 (not_exists.1 some b), not_not.1 (not_exists.1 some b'), mul_zero, mul_zero, sub_zero]

theorem w460800 [CommGroup G] (c : w462873 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y))
    (first : ∀ w ∈ V, ∃ u : κ' → ι → MvPolynomial ι L, (∀ j l, (u j l).totalDegree ≤ g) ∧
      w926730 Has V (fun Q => Q * w⁻¹) u)
    (second : ∀ w ∈ V, ∃ u : κ' → ι → MvPolynomial ι L, (∀ j l, (u j l).totalDegree ≤ g) ∧
      w926730 Has V (fun Q => w * Q⁻¹) u)
    (P : G) (H : Subgroup G) (hH : ∀ b ∈ H, P * b ∈ V) :
    ∃ H' : Subgroup G, H ≤ H' ∧ (∀ b ∈ H', P * b ∈ V) ∧
      v604456 Has (w894293 (Fintype.card ι) (g + 1)) H' ∧
      v604456 Has (w894293 (Fintype.card ι) (g + 1) * g) ((P * ·) '' H') := by
  let W : Set G := {w | ∀ h ∈ H, w * h ∈ V}
  have sub {w : G} (hw : w ∈ W) : w ∈ V := mul_one w ▸ hw 1 H.one_mem
  have w050415 {w b : G} (hw : w ∈ W) (hb : ∀ w ∈ W, w * b ∈ V) : w * b ∈ W := fun h hh => by
    rw [mul_right_comm]
    exact hb _ fun h' hh' => by rw [mul_assoc]; exact hw _ (H.mul_mem hh hh')
  let H' : Subgroup G :=
    { carrier := {b | (∀ w ∈ W, w * b ∈ V) ∧ ∀ w ∈ W, w * b⁻¹ ∈ V}
      one_mem' := ⟨fun w hw => by simpa using sub hw, fun w hw => by simpa using sub hw⟩
      mul_mem' := fun {a b} ha hb => ⟨fun w hw => by rw [← mul_assoc]; exact hb.1 _ (w050415 hw ha.1),
        fun w hw => by rw [mul_inv, ← mul_assoc]; exact hb.2 _ (w050415 hw ha.2)⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hP : P ∈ W := hH
  have sep : v604456 Has (w894293 (Fintype.card ι) (g + 1)) H' := by
    intro a ha out
    by_cases h₁ : ∃ w ∈ W, ¬ ∃ b ∈ (fun Q => Q * w⁻¹) '' V, Has b a
    · obtain ⟨w, hw, no⟩ := h₁
      obtain ⟨u, hu, given⟩ := first w (sub hw)
      obtain ⟨p, dp, w951349, zero⟩ := w471003 c deg cut hu given a ha no
      exact ⟨p, dp, w951349, fun z ⟨b, hb, hz⟩ => zero z ⟨b, ⟨w * b, hb.1 w hw, by simp⟩, hz⟩⟩
    by_cases h₂ : ∃ w ∈ W, ¬ ∃ b ∈ (fun Q => w * Q⁻¹) '' V, Has b a
    · obtain ⟨w, hw, no⟩ := h₂
      obtain ⟨u, hu, given⟩ := second w (sub hw)
      obtain ⟨p, dp, w951349, zero⟩ := w471003 c deg cut hu given a ha no
      exact ⟨p, dp, w951349, fun z ⟨b, hb, hz⟩ => zero z ⟨b, ⟨w * b⁻¹, hb.2 w hw, by simp⟩, hz⟩⟩
    obtain ⟨b, -, hb⟩ := not_not.1 fun no => h₁ ⟨P, hP, no⟩
    refine (out ⟨b, ⟨fun w hw => ?_, fun w hw => ?_⟩, hb⟩).elim
    · obtain ⟨_, ⟨Q, hQ, rfl⟩, w994966⟩ := not_not.1 fun no => h₁ ⟨w, hw, no⟩
      simpa [c.ext hb w994966] using hQ
    · obtain ⟨_, ⟨Q, hQ, rfl⟩, w994966⟩ := not_not.1 fun no => h₂ ⟨w, hw, no⟩
      simpa [c.ext hb w994966] using hQ
  refine ⟨H', fun h hh => ⟨fun w hw => hw h hh, fun w hw => hw _ (H.inv_mem hh)⟩, fun b hb => hb.1 P hP, sep, ?_⟩
  obtain ⟨u, hu, given⟩ := first P (sub hP)
  have eq : (P * ·) '' H' = {Q | Q ∈ V ∧ Q * P⁻¹ ∈ (H' : Set G)} := by
    ext Q
    refine ⟨?_, fun h => ⟨_, h.2, by simp⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact ⟨hb.1 P hP, by simpa using hb⟩
  rw [eq]
  exact sep.v499985 c deg cut hu given (pow_pos (Nat.succ_pos _) _) ⟨1, H'.one_mem⟩

end w439130.w440548
