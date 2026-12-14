import P.M48846
import P.M62452

namespace w595962

open w242173.K w242173.K.w561525 Matrix w123946

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w784501 (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← w368857, ← w347996 q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem w621923 {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := w319795 l l'
  rw [← h₂, ← h₄, w370283, w542873] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have w271445 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert w784501 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem w489998 (h : w421579 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : w529675 (Fin g) 2) :
    ∃ (u : ℂ) (r : w529675 (Fin g) M), IsOfFinOrder u ∧ v159054 1 (v749107 b) (w385834 Ω) (v422919 M l) = u * w071700 M Ω r := by
  obtain ⟨n, r, e⟩ := w480518 h M₀ hM l b
  refine ⟨_, r, ?_, (w791820 h _ b).symm.trans e⟩
  rw [← w368857]
  simpa using w784501 (n * (1 / M ^ (2 : ℕ)))

theorem w010727 (h : w421579 Ω) (c : w529675 (Fin g) 8) :
    w071700 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * w252331 Ω c := by
  have e := w791820 h 0 c
  simp only [v159054, w313575, zero_add, Complex.ofReal_zero, mul_zero, w287139, one_mul, v779970, v761929, of_apply] at e
  simp only [w071700, ← e, w324956, ex, Option.elim, one_mul, ← tsum_mul_left, w252331]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [v749107, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [w040329]; push_cast; ring

theorem w321539 (h : w421579 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : w529675 (Fin g) M) :
    ∃ (u : w529675 (Fin g) 2 → ℂ) (s : _ → w529675 (Fin g) M) (t : _ → w529675 (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * w071700 M Ω r ^ 4 = ∑ d, u d * (w071700 M Ω (s d) * w252331 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : w529675 (Fin g) 2 → ℚ, ∀ a : Fin 4 → w811617 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, w385834 Ω (v382633 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + w419095 (w837989 b) (∑ j, a j) : ℚ) * ∏ i, w385834 Ω (v382633 (a i + w837989 b)) := (w603196 h two_ne_zero).w833144
  have e := hc ![w837989 r + w837989 r, 0, 0, 0]
  have w755921 : ((2 : ℕ) : ℚ)⁻¹ • (w837989 r + w837989 r) = w837989 r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : w385834 Ω (v382633 (-w837989 r)) = w385834 Ω (v382633 (w837989 r)) := (w603196 h two_ne_zero).even _
  have real {m : ℕ} (b : w529675 (Fin g) m) : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]
  have sum (b : w529675 (Fin g) 2) : v382633 (w837989 r + w837989 r + w837989 b) = v422919 M (up r + up r) + v749107 b := by
    rw [v422919, w240570, smul_add, ← w971033]
    ext <;> simp [v382633, w837989, v749107]
  have zero : v422919 (ν := Fin g) 8 0 = 0 := by rw [v422919, w488219, smul_zero]
  choose u s hu k using w489998 h M₀ hM (up r + up r)
  choose u' t hu' k' using w489998 h (M := 8) (by decide) (by decide) 0
  simp only [zero, v159054, w313575, zero_add, Complex.ofReal_zero, mul_zero, w287139, one_mul,
    w010727 h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, w755921, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((w784501 (c d + w419095 (w837989 d) (w837989 r + w837989 r))).mul ((w621923 (w221882 d)
    (b := v422919 M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (w784501 (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [w071700, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : w385834 Ω (v422919 M (up r + up r) + v749107 d) =
      ex ((-1 : ℤ) * sym (v749107 d) (v422919 M (up r + up r))) * (u d * w071700 M Ω (s d)) := by
    rw [← k, v159054, ← mul_assoc, ← w958366]
    simp [w287139]
  rw [this]
  ring

end w595962
