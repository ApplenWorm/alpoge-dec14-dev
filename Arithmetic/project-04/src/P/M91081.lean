import P.M92971
import P.M01073
import P.M70710
set_option autoImplicit false
open E291425 w744256 w406393 w077334.w618655
open MvPolynomial (aeval optionEquivLeft)
open w456828.B.Z (w236634 w122795 w788286)
noncomputable section

namespace w930540.w678027
variable {Ω : Type} [Field Ω] [Algebra w340002 Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : w340002} {p : Polynomial Ω} {p' : Polynomial w340002}
def w625294 (O : ValuationSubring Ω) (u : Ω) (c : w340002) : Prop := O.valuation (u - algebraMap w340002 Ω c) < 1
omit [Algebra w340002 Ω] in
theorem w942729 (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra w340002 Ω] in
theorem v791575 (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra w340002 Ω] in
theorem v387518 (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : w625294 O u c) (h' : w625294 O u' c') : w625294 O (u + u') (c + c') := by
  unfold w625294; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : w340002) : w625294 O (algebraMap w340002 Ω c) c := by simp [w625294]
theorem w855738 (h : ∀ i, w625294 O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap w340002 Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => w942729 (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem w382967 (c : w340002) : (p'.map (algebraMap w340002 Ω)).eval (algebraMap w340002 Ω c) = algebraMap w340002 Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (w220534 : ∀ c, algebraMap w340002 Ω c ∈ O)
include w220534
theorem w389279 (c : w340002) : O.valuation (algebraMap w340002 Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (w220534 c)
theorem w180622 (h : c ≠ 0) : O.valuation (algebraMap w340002 Ω c) = 1 := (w389279 w220534 c).antisymm (not_lt.1 fun l => by
  have := w942729 l (w389279 w220534 c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : w625294 O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (w389279 w220534 c)
  rwa [sub_add_cancel] at this
theorem v122109 (h : w625294 O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (w180622 w220534 n).symm)).trans (w180622 w220534 n)
theorem mul (h : w625294 O u c) (h' : w625294 O u' c') : w625294 O (u * u') (c * c') := by
  unfold w625294
  rw [show u * u' - algebraMap w340002 Ω (c * c') = (u - algebraMap w340002 Ω c) * u' + (u' - algebraMap w340002 Ω c') * algebraMap w340002 Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (w942729 h (le w220534 h')) (w942729 h' (w389279 w220534 c))
theorem v308409 (h : w625294 O u c) (n : c ≠ 0) : w625294 O u⁻¹ c⁻¹ := by
  have e := v122109 w220534 h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap w340002 Ω)).2 n
  unfold w625294
  rw [show u⁻¹ - algebraMap w340002 Ω c⁻¹ = (u - algebraMap w340002 Ω c) * -(u⁻¹ * algebraMap w340002 Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact w942729 h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact w389279 w220534 _)
theorem v481252 {R κ : Type} [CommRing R] {_ : Algebra R w340002} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap w340002 Ω (algebraMap R w340002 a))
    {w : κ → Ω} {ξ : κ → w340002} (h : ∀ l, w625294 O (w l) (ξ l)) (P : MvPolynomial κ R) : w625294 O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul w220534 hp (h i)
theorem w646542 {κ : Type} {_ : Algebra ℤ w340002} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → w340002} (h : ∀ l, w625294 O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    w625294 O (aeval w P) (aeval ξ P) := v481252 w220534 (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem v958648 (h : ∀ i, w625294 O (p.coeff i) (p'.coeff i)) (c : w340002) : w625294 O (p.eval (algebraMap w340002 Ω c)) (p'.eval c) := by
  have := w855738 h (w389279 w220534 c)
  rwa [w382967] at this
theorem v485831 (h : ∀ i, w625294 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, w625294 O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := w855738 h l
  have b := v387518 (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap w340002 Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (w389279 w220534 c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [w382967, w180622 w220534 hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, w625294 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ w625294 O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := v958648 w220534 h c
  have b := v387518 (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (w389279 w220534 c') (w389279 w220534 c))
  rw [w625294, e, map_zero, sub_zero] at a
  rw [v122109 w220534 (v958648 w220534 h c') hc] at b
  exact a.not_ge b
end

theorem val : w026662 := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, w625294 M.O u c → M.v753664 u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (v481252 M.w220534 (fun _ => rfl) h P), fun P => k (w646542 M.w220534 h P)⟩,
    fun u h n => k (v308409 M.w220534 h n), fun p p' c h n e => (lift M.w220534 (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [w625294])).1, fun _ => rfl⟩
  rw [← w788286, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => w236634 (w122795 hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => v122109 M.w220534 (w646542 M.w220534 M.pt _) (ne j n)
  have v := v791575 (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := v485831 (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] w340002)) M.w220534 (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact w646542 M.w220534 M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [w625294, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end w930540.w678027
