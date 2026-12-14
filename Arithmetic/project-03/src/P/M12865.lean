import P.M08914
import P.M06372
import P.M41622

namespace w595962

open w242173.K w242173.K.w561525 Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w726251 (h : w421579 Ω) (a : V (Fin g)) (b : w529675 (Fin g) M) :
    w304546 M Ω (w443008 Ω a) b = ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) * w855666 b * v159054 1 (v749107 b) (w385834 Ω) a := by
  have e := congrFun (w177509 (P := (Ω, w443008 Ω a)) h b) (.inl (.inl true))
  simp only [w899672, w457676, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, one_mul] at e
  rw [e, w284339 h.1, mul_mul_mul_comm, ← w340837, neg_add_cancel, w340790, one_mul]

theorem w637125 (h : w421579 Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : w529675 (Fin g) M, w304546 M Ω (w443008 Ω a) b = d * w855666 b * v779970 M Ω a b := by
  exact ⟨_, w384488 _, fun b => by rw [w726251 h, w791820 h]⟩

theorem w093723 (h : w421579 Ω) (b : w529675 (Fin g) M) :
    Differentiable ℂ fun z => w304546 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.w499379.v159054 h (v749107 b)
  obtain ⟨P, hP⟩ := h.w867373
  have e : (fun z => w304546 M Ω z b) = fun z => w855666 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, w726251 h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← w340837, neg_add_cancel,
      w340790, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem w971154 (h : w421579 Ω) (b : w529675 (Fin g) M) : (fun z => w304546 M Ω z b) ≠ 0 := by
  refine fun e => h.w202960 (funext fun a => ?_)
  have e₁ := congrFun e (w443008 Ω (a - v749107 b))
  rw [w726251 h, v159054, sub_add_cancel] at e₁
  simpa [w855666, w384488] using e₁

private theorem w837238 (h : w421579 Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : v779970 M Ω a = c • v779970 M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    v159054 1 (v422919 M u) (w385834 Ω) a = c * v159054 1 (v422919 M u) (w385834 Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := v040221 (m := M) u
  obtain ⟨v, w573381⟩ := hr 0
  have e₀ : up (0 : w529675 (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at w573381
  have e₁ : v422919 M u = v749107 r + w502884 v := by
    rw [v422919, w573381, w240570, w586524, smul_add, w971033, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := w883849 1 (v749107 r) (w502884 v) (w385834 Ω)
  rw [h.w518426, w006831] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, w791820 h, w791820 h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (w714227 ((1 : ℝ) * sym (w502884 v) (v749107 r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem w629705 (h : w421579 Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : v779970 M Ω a = c • v779970 M Ω a') : ∃ l, a - a' = (M : ℝ) • w502884 l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have w755921 (u) (t : w529675 (Fin g) 2) : v422919 M (u + (j : ℤ) • up t) = v422919 M u + v749107 t := by
    rw [v422919, v422919, w240570, w586524, smul_add, w971033, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : v422919 M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [v422919, w488219, smul_zero]
  obtain ⟨m, hm⟩ := h.v803332 (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := w837238 h hM e (0 + (j : ℤ) • up t)
    rw [w755921, zero, zero_add] at e₁
    simpa only [w242173.K.v821038, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + w502884 ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, w586524, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (w502884 l) a' : ℝ)) *
      ex ((2 * sym (v422919 M u) (w502884 l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (w971493 h even_two two_ne_zero (a' + v422919 M u))
    have e₁ := w837238 h hM e (u + (j : ℤ) • up t)
    rw [w755921, ha, w296844 h] at e₁
    have n₁ : v159054 1 (v422919 M u + v749107 t) (w385834 Ω) a' ≠ 0 := by
      rw [w791820 h, v159054, add_assoc] at ht
      exact mul_ne_zero (w714227 _) (right_ne_zero_of_mul ht)
    have e₂ : sym (v749107 t) (w502884 l) = sym (w502884 (up t)) (w502884 m) := by
      rw [hl, w586524, w971033, w370283, w542873]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, w728276, e₂, w319795]
    congr 1
    refine (w001669 ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (w502884 u) (w502884 l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, w672494 (w502884 l) 0, w313575, neg_zero, mul_zero, ofReal_zero, w287139,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (w714227 _))] at e₁
    obtain ⟨k, hk⟩ := w431108 e₁
    rw [v422919, w370283, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [w547102] at this
    simp [sym, w502884] at this ⊢
    linarith
  · have := hk₂ i
    rw [w047407] at this
    simpa [sym, w502884] using this

theorem w107362 (h : w137641 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : w935068 g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, w304546 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, w304546 M Ω z c / w304546 M Ω z b ≠
            w304546 M Ω z' c / w304546 M Ω z' b := by
  refine ⟨_, w939920 (w093723 (M := M) h b) (w971154 h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' w337609 w206291 ne => ?_⟩
  by_contra hc
  push Not at hc
  have w122896 : z = w443008 Ω (q, p) := w337609.trans (add_comm _ _)
  have w008240 : z' = w443008 Ω (q', p') := w206291.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := w637125 (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := w637125 (M := M) h (q', p')
  rw [← w122896] at hd
  rw [← w008240] at hd'
  obtain ⟨l, hl⟩ := w629705 h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * w304546 M Ω z b / (d * w304546 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : w304546 M Ω z b ≠ 0 := hz
      have n₂ : w304546 M Ω z' b ≠ 0 := hz'
      have n₃ : w855666 c ≠ 0 := w384488 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [w337609, w206291, e₁, e₂])

end w595962
