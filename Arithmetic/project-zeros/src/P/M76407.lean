module
public import P.M40442
public import P.M59124
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766.w468148

open w883580 w357961 w357961.w080701 w903466

private def w819209 (sc : w816080) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : w816080 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105.trans (by linarith [sc.w487912])
  w487912 := by linarith [sc.w487912]
  w935568 := hG
  w126749 := by have := sc.w487912; positivity
  w174030 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.w487912]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  w282656 := sc.w282656
  w840497 := hτ
  w659948 := by
    have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
    refine le_trans (pow_le_pow_left₀ (by have := sc.w487912; positivity) ?_ 20) sc.w659948
    exact div_le_div_of_nonneg_left w736210 sc.w126749 he

private theorem w403495 {c j : ℕ} {sc : w816080} {g : w566519} {T'' : ℝ} (hW : w386538 c sc g sc.T)
    (w414016 : sc.T ≤ T'') (w462571 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    w386538 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := hW
  have w404670 : 0 < T'' := by linarith [sc.w487912]
  refine ⟨h1.trans w414016, h2.trans w414016, w462571.trans h3, hb.trans h4, hb.trans h5, w911673, fun P hP => ?_, w376869⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) w462571
  gcongr

private theorem w997443 {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem w181075 (hS : w416668) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : w883580.w178017) (sc : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      w192698 k (w197611 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (w197611 sc k hG he).T / 2 →
      ∀ (J : w.w514595 sc Q a) (J₀ : w.w514595 (w197611 sc k hG he) Q₀ a),
      ∃ (S : w816080) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.w514595 S Q₂ a) ∧ (∃ J' : w.w514595 S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.w514595 S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := w334618 hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ w181343 hG he _ Q _ w119461 Q₀ _ w938919 J J₀
  obtain ⟨⟨⟨w682459, w665466⟩, hW⟩, w568790, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := w181343
  have hT := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have w841855 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have w236722 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ w857782 hj
  have w829595 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ w813904 hj
  have w203463 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (w841855 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have w532205 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := w203463.trans (w829595 _ (by omega))
  have w462571 : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (w841855 _).trans (w236722 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; linarith)
  have w533035 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (h1.trans he1) (by norm_num)
    exact sc.w840497.trans (h2.trans (h1.trans w682459))
  have w533919 : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have w944894 : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.w126749]
  have w438600 : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have w180288 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [w180288]
    exact w533035.trans (inv_anti₀ (by positivity) ((w841855 28).trans (w236722 _ (by omega))))
  have w394784 : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have w417284 : 1 ≤ sc.G := by linarith
    refine max_le w394784 ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w417284 (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have w501123 : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log w307765]
    exact Real.exp_le_exp.2 (by linarith)
  have w686030 : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have w307765 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log w307765]
    exact Real.exp_le_exp.2 (w938919.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have w206306 : 1 ≤ sc.lo := (one_le_pow₀ w813904).trans hW.2.2.2.1
  have w722820 : 1 ≤ sc.Y := w206306.trans sc.w498222
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w692140 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
  have w146394 : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left w692140 hn1) sc.w746105
  have w108896 : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 w146394
  have w515559 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.w746105)
  have w655147 : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) w857782).trans (le_self_pow₀ w813904 (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.w498222.trans w108896))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    w532205.trans (hW.2.2.2.1.trans (sc.w498222.trans w108896))
  have w040810 : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) w655147).trans w665466
  have w238005 : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, w954857⟩ := w997443 w238005
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have w900818 : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have w941211 : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, w501123]; exact Nat.floor_le (by positivity)
  have w173544 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have w117204 : NeZero Q₂ := ⟨w173544.ne'⟩
  have w036682 : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right w040810 (Nat.cast_nonneg _))
  have w099323 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul w515559 hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := w819209 sc w394784 w944894 w438600
  have w414016 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have w666710 : w386538 cH sc g ((4 * sc.T) ^ 6) := w403495 hW (by linarith) w462571 w532205
  have w328628 : w386538 cH S g ((4 * sc.T) ^ 6) := w666710
  have w532384 : w849085 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have w328581 : Nonempty (w.w514595 S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) w414016 le_rfl w328628 (w532205.trans w568790) (w533035.trans (inv_anti₀ (by positivity) w462571)) w665466
      a Q₂ w532384 hon hle w099323 w941211
  obtain ⟨J', hJ'⟩ := w178017.w514595.v746314 w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    w944894 le_rfl le_rfl J.hat
  obtain ⟨J₀', w713156⟩ := w178017.w514595.v746314 w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) w533919 hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, w941211, w328581, ⟨J', hJ'⟩, J₀', w713156⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ w404670.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact w533035.trans (inv_anti₀ (by positivity) (w236722 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end w920300.w614766.w468148
