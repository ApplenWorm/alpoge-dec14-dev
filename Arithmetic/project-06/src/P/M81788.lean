module
public import P.M13135
public import P.M67741
public import P.M93375

@[expose] public section

open w387988 UpperHalfPlane Matrix Finset WeierstrassCurve
open scoped MatrixGroups Classical

namespace w461327.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

def w532075 (p : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) : ℂ := w258430 0 p * w709496 0 p a τ

omit [Fact p.Prime] in
theorem w310122 (P : w196953) (a : Fin 2 → ZMod p) : w532075 p a P.τ = 12 * p * P.c₄ * P.c₆ * P.x p a := by
  have := w714672 P
  simp only [w532075, w258430, w709496, w196953.c₄, w196953.c₆, w196953.x, ← P.w739387]
  simp; field_simp

def w287700 {R : Type} [CommRing R] (p : ℕ) (j x y s t : R) : Prop :=
  (s + t) * (x - y) ^ 2 = 2 * (x + y) * (x * y - 3 * p ^ 2 * (j * (j - 1728))) - 8 * p ^ 3 * (j * (j - 1728) ^ 2)

omit [Fact p.Prime] in
theorem w287700.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {j x y s t : R} (h : w287700 p j x y s t) :
    w287700 p (f j) (f x) (f y) (f s) (f t) := by
  simpa only [w287700, map_mul, map_add, map_sub, map_pow, map_ofNat, map_natCast] using congrArg f h

theorem w867052 {α β : ℂ} (P Q : (⟨0, 0, 0, α, β⟩ : WeierstrassCurve ℂ).toAffine.Point) (h1 : P ≠ 0) (h2 : Q ≠ 0)
    (h3 : P + Q ≠ 0) (h4 : P - Q ≠ 0) : ((P + Q).xRep 0 + (P - Q).xRep 0) * (P.xRep 0 - Q.xRep 0) ^ 2 =
      2 * (P.xRep 0 + Q.xRep 0) * (P.xRep 0 * Q.xRep 0 + α) + 4 * β := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl h1
  rcases Q with _ | ⟨x', y', h'⟩
  · exact absurd rfl h2
  have n : x ≠ x' := fun e => (Affine.Point.X_eq_iff.1 e).elim (fun e => h4 (sub_eq_zero.2 e))
    fun e => h3 (add_eq_zero_iff_eq_neg.2 e)
  have e := (Affine.equation_iff _ _).1 h.1
  have e' := (Affine.equation_iff _ _).1 h'.1
  have := sub_ne_zero.2 n
  rw [sub_eq_add_neg (Affine.Point.some _ _ h), Affine.Point.neg_some, Affine.Point.add_of_X_ne n,
    Affine.Point.add_of_X_ne n]
  simp only [Affine.Point.xRep_some, cons_val_zero, Affine.addX, Affine.slope_of_X_ne n, Affine.negY] at e e' ⊢
  field_simp
  linear_combination 2 * e + 2 * e'

theorem w072722 (τ : ℍ) {a b : Fin 2 → ZMod p} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0) :
    w287700 p (w949631 τ) (w532075 p a τ) (w532075 p b τ) (w532075 p (a + b) τ) (w532075 p (a - b) τ) := by
  obtain ⟨P, rfl⟩ := w121997 τ
  obtain ⟨φ, -, k, x⟩ := w247113 ⟨0, 0, 0, -(w177084 P.τ).g₂ / 4, -(w177084 P.τ).g₃ / 4⟩ (w177084 P.τ)
    ⟨by simp [c₄, b₂, b₄]; ring, by simp [c₆, b₂, b₄, b₆]; ring⟩
  have ad : ∀ a b : Fin 2 → ZMod p, φ (w030968 p (a + b) P.τ) = φ (w030968 p a P.τ) + φ (w030968 p b P.τ) :=
    fun a b => by
      rw [← map_add, ← sub_eq_zero, ← map_sub, k]
      convert (C.v863220 (N := p) (w := fun i => ((a + b) i).val - (a i).val - (b i).val)).2 fun i => by simp using 1
      simp only [C.w528696, C.v749107]; push_cast; ring
  have w582664 : φ (w030968 p (a - b) P.τ) = φ (w030968 p a P.τ) - φ (w030968 p b P.τ) := by
    rw [eq_sub_iff_add_eq, ← ad, sub_add_cancel]
  have n : ∀ {a}, a ≠ 0 → φ (w030968 p a P.τ) ≠ 0 := fun h z => h (C.w318431.1 ((k _).1 z))
  have c := w867052 _ _ (n h1) (n h2) (ad a b ▸ n h3) (w582664 ▸ n h4)
  rw [← ad, ← w582664, x _ (mt C.w318431.1 h1), x _ (mt C.w318431.1 h2), x _ (mt C.w318431.1 h3), x _ (mt C.w318431.1 h4)] at c
  have := w714672 P
  simp only [w287700, w310122, w014286]
  rw [w309507]
  simp only [b₂, w196953.x, w102959] at c ⊢
  have w033666 : (w177084 P.τ).g₂ = P.c₄ * P.u ^ 2 / 12 := by simp only [w196953.c₄, w235363]; field_simp
  have w727708 : (w177084 P.τ).g₃ = P.c₆ * P.u ^ 3 / 216 := by simp only [w196953.c₆, w325411]; field_simp
  rw [w033666, w727708] at c
  field_simp
  linear_combination 1728 * p ^ 3 * P.c₄ ^ 3 * P.c₆ ^ 3 * c

omit [Fact p.Prime] in
theorem w653044 {R : Type} [CommRing R] {j j' x y z s t s' t' : R} (a : w287700 p j x y s t) (a' : w287700 p j' x y s t)
    (b : w287700 p j x z s' t') (b' : w287700 p j' x z s' t') (u : IsUnit ((6 * p) ^ 3 * (y - z) * (j * (j - 1728)) : R)) :
    j = j' := by
  have u1 := isUnit_of_mul_isUnit_left u
  have e : j * (j - 1728) = j' * (j' - 1728) := u1.mul_left_cancel (by
    unfold w287700 at *; linear_combination 36 * p * (a - a' - b + b'))
  exact u.mul_left_cancel (by
    unfold w287700 at *
    linear_combination 27 * (y - z) * (a - a') - (y - z) * (162 * p ^ 2 * (x + y) + 216 * p ^ 3 * (j' - 1728)) * e)

theorem w258025 (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    w891620 (w893473 l B) τ (w932128 l B τ) ∧ (w893473 l B).det = l := by
  have h : (0 : ℝ) < l := by exact_mod_cast hl
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rcases B with _ | k <;> simp only [w891620, w932128, w893473]
  · rw [ofComplex_apply_of_im_pos (by simpa using mul_pos h τ.im_pos)]; simp [hl]
  · rw [ofComplex_apply_of_im_pos (by simpa using div_pos τ.im_pos h)]; simp [hl]; field_simp

theorem w557347 (Φ : w389865) (hl : l.Prime) {τ : ℍ} (h : w949631 τ ∈ O) (B) : w949631 (w932128 l B τ) ∈ O := by
  obtain ⟨Ψ, d, -, e⟩ := Φ l hl
  have e := e τ (w949631 (w932128 l B τ))
  rw [prod_eq_zero (mem_univ B) (sub_self _), eq_comm, add_eq_zero_iff_eq_neg] at e
  generalize w949631 (w932128 l B τ) = z at e ⊢
  rw [← O.valuation_le_one_iff] at h ⊢
  by_contra! c
  have c' := one_lt_pow₀ c hl.ne_zero
  have e := congrArg O.valuation e
  rw [map_mul, Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow]; exact (pow_le_one' h _).trans_lt c),
    Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow]; exact h.trans_lt c'), Valuation.map_neg, map_pow, map_mul] at e
  refine (lt_mul_of_one_lt_left (zero_lt_one.trans c') c).not_ge (e.trans_le (mul_le_of_le_one_of_le
    ((O.valuation_le_one_iff _).2 (natCast_mem O l)) ?_))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun m hm => ?_
  simp only [Fin.prod_univ_two, map_mul, map_pow, cons_val_zero, cons_val_one]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).2 (intCast_mem O _)) (mul_le_of_le_one_of_le
    (pow_le_one' h _) (pow_le_pow_right' c.le ((MvPolynomial.monomial_le_degreeOf 1 hm).trans (d 1))))

theorem w016743 (hl : l.Prime) (w911673 : ¬l ∣ 6 * p) {P : w196953} (c : P.c₄ ∈ O) (u : Option (Fin 2 → ZMod p) → ℂ)
    (hu : ∀ i, u i ∈ O) : MvPolynomial.eval u (w437322 0 p l P.τ) / l ∈ O := by
  obtain ⟨law, ex⟩ := w198852 0 p l hl w911673
  rw [MvPolynomial.eval_eq', sum_div]
  refine sum_mem fun m _ => ?_
  rw [mul_div_right_comm]
  refine mul_mem ?_ (prod_mem fun i _ => pow_mem (hu i) _)
  have := w440474 (O := O) (N := p) (fun g P => (w437322 0 p l (g • P.τ)).coeff m / l) (fun g g' e => ?_)
    (fun g k P => by simp only [v089970, mul_smul]) (fun g => ?_) c
  · rwa [one_smul] at this
  · have : w227966 (N := p) g⁻¹ = w227966 g'⁻¹ := funext fun a => w107572 g (by
      rw [← w516939, e, ← w516939, inv_mul_cancel, inv_mul_cancel])
    unfold w227966 at this
    simp only [inv_inv] at this
    simp only [law]
    rw [this]
  · obtain ⟨A, β, b, h⟩ := ex m g
    refine w687686 (A := A) (φ := .mk fun n => β n / l) (f := fun τ => (w437322 0 p l (g • τ)).coeff m / l)
      (fun τ => by simpa [mul_div_assoc, div_mul_eq_mul_div] using (h.2 τ).div_const (l : ℂ)) fun n => ?_
    obtain ⟨x, hx, e⟩ := b n
    rw [PowerSeries.coeff_mk, e, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hl.ne_zero)]
    exact w517324 (N := p) hx

theorem v207764 {ι : Type} (s : Finset ι) (z : ι → ℂ) (h : ∀ i ∈ s, z i ∈ O) :
    ∃ y ∈ O, ∀ i ∈ s, O.valuation (y - z i) = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | n
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_root (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) - Polynomial.C 1)
    (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simpa using n.ne_empty))
  have e : ∏ i ∈ s, O.valuation (y - z i) = 1 := by
    rw [← map_prod, ← map_one O.valuation]
    simpa [Polynomial.eval_prod, sub_eq_zero] using congrArg (fun x => O.valuation (x + 1)) e
  have m : y ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra! c
    rw [prod_congr rfl fun i hi => Valuation.map_sub_eq_of_lt_left _
      (((O.valuation_le_one_iff _).2 (h i hi)).trans_lt c), prod_const] at e
    exact (one_lt_pow₀ c n.card_pos.ne').ne' e
  exact ⟨y, m, (prod_eq_one_iff_of_le_one fun i hi => (O.valuation_le_one_iff _).2 (sub_mem m (h i hi))).1 e⟩

theorem w630204 {ι κ : Type} [Fintype κ] (d : κ → ι → ℂ) (s : Finset ι) : ∃ u : ι → ℂ, (∀ a, u a ∈ O) ∧
    ∀ B, ∀ a ∈ s, O.valuation (d B a) ≤ O.valuation (∑ a ∈ s, u a * d B a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨y, hy, e⟩ := v207764 (O := O) (univ.filter fun B => -(∑ a ∈ s, u a * d B a) / d B a ∈ O) _
      fun B hB => (mem_filter.1 hB).2
    refine ⟨Function.update u a y, fun b => by rcases eq_or_ne b a with rfl | c <;> simp [*], fun B => ?_⟩
    rw [sum_insert ha, Function.update_self, sum_congr rfl fun b hb => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]]
    have h := h B
    have e := fun x => e B (mem_filter.2 ⟨mem_univ _, x⟩)
    generalize ∑ a ∈ s, u a * d B a = S at h e ⊢
    suffices k : O.valuation (d B a) ≤ O.valuation (y * d B a + S) ∧ O.valuation S ≤ O.valuation (y * d B a + S) from
      fun b hb => (mem_insert.1 hb).elim (fun z => z ▸ k.1) fun z => (h b z).trans k.2
    rcases eq_or_ne (d B a) 0 with z | z
    · simp [z]
    rcases lt_or_ge (O.valuation (d B a)) (O.valuation S) with c | c
    · rw [Valuation.map_add_eq_of_lt_right _ (by
        rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hy)).trans_lt c)]
      exact ⟨c.le, le_rfl⟩
    · rw [show y * d B a + S = (y - -S / d B a) * d B a by field_simp; ring, map_mul, e (by
        rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ c zero_le), one_mul]
      exact ⟨le_rfl, c⟩

end
end w461327.I
