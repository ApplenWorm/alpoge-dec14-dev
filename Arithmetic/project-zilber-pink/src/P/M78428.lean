import P.M24435
import P.M77142

set_option autoImplicit false
noncomputable section
namespace w399838.w564252
open Polynomial w399838.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem v254817 (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem w468156 (w085240 : w061500) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : w123946 R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((w085240 R _ (w085240 R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((w085240 R z h).2.2.2.2.2.1 p hp b V l)) this
theorem v863990 (w085240 : w061500) : w844658 := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (v405338.ι ℂ Unit) ℂ, v071449 R P → w123946 R (ev () P) := fun P h => by
    have : IsEmpty (v405338.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, v254817 hq m⟩ () ⟨V, v254817 hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [w468156 w085240 hq c m (k P u), w468156 w085240 hq c m (k Q v), w468156 w085240 hp b l (k P u), w468156 w085240 hp b l (k Q v)]
  split_ifs <;> simp
theorem w230733 (R : ℕ) : {z : ℂ | w123946 R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem v866149 (w085240 : w061500) : w486047 := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, w223984⟩ := w641148 (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := v537254 (w230733 R) (fun z t => ⟨w566179 (w085240 R z t).2.2.2.2.1, w566179 (w085240 R _ (w085240 R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le w223984
  have w371077 : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have w105420 : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ w371077 _ (d ⟨V, w105420⟩ (u * x, y) ⟨V, w105420⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (w278090 (pow_mem (mul_mem (natCast_mem V _) w371077) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end w399838.w564252
