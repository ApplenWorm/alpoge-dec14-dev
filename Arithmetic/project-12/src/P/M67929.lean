import P.M72668
import P.M86628

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554 Polynomial IntermediateField

theorem w885394 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem w999443 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => w885394 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ w586492
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => w586492 (Subtype.ext (by simp [e]))
  have w911673 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := w911673
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have w376869 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at w376869
  exact (mul_lt_one_of_lt_of_le h1 h7).ne w376869

theorem w850500 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : w030724 k L) :
    (v566686 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => w999443 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem w808991 : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
omit [CharZero K] in
theorem w959716 {x : F} {c : K} {n : ℕ} (hn : n ≠ 0) (e : x ^ n = ι c) : ∃ r, x = ι r := by
  have : IsIntegral K x := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (e ▸ isIntegral_algebraMap)
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible this))
  exact ⟨r, hr.symm⟩
omit [IsAlgClosed K] in
theorem v395425 (h : v078632 D) {x y : F} (hy : y ≠ 0) (e : x ^ 8 + y ^ 8 = 1) : D x = 0 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have e1 : x ^ 7 * D x + y ^ 7 * D y = 0 := by
    have := congrArg D e
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    linear_combination (1 / 8) * this
  have e2 : D x = y ^ 7 * (y * D x - x * D y) := by linear_combination x * e1 - D x * e
  have key : ∀ n ≤ 1, ∃ c, x ^ n * (y * D x - x * D y) = ι c := fun n hn => h.const _ fun u hu => by
    rcases le_or_gt (u x) 1 with b | b
    · have b' : u y ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
        rw [← map_pow, show y ^ 8 = 1 - x ^ 8 by linear_combination e]
        exact u.map_sub_le (map_one u).le (by rw [map_pow]; exact pow_le_one' b 8))
      rw [map_mul, map_pow]
      refine mul_le_one' (pow_le_one' b n) (u.map_sub_le ?_ ?_) <;> rw [map_mul]
      exacts [mul_le_one' b' (h.reg u hu _ b), mul_le_one' b (h.reg u hu _ b')]
    · have p : 0 < u x := zero_lt_one.trans b
      have x0 : x ≠ 0 := u.ne_zero_iff.1 p.ne'
      have b' : u y = u x := (pow_left_inj₀ zero_le' zero_le' (by norm_num : 8 ≠ 0)).1 (by
        rw [← map_pow, ← map_pow, show y ^ 8 = 1 - x ^ 8 by linear_combination e]
        exact u.map_sub_eq_of_lt_right (by rw [map_one, map_pow]; exact one_lt_pow₀ b (by norm_num)))
      have w583709 := h.reg u hu x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ b.le)
      rw [D.leibniz_inv, smul_eq_mul, e2, neg_mul, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, map_inv₀, b',
        ← mul_assoc, show (u x)⁻¹ ^ 2 * u x ^ 7 = u x ^ 5 by
          rw [inv_pow, show 7 = 2 + 5 from rfl, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 2 p.ne')]] at w583709
      rw [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_right' b.le (by omega)) le_rfl).trans w583709
  obtain ⟨c, hc⟩ := key 0 zero_le_one
  obtain ⟨c', hc'⟩ := key 1 le_rfl
  rw [pow_zero, one_mul] at hc
  rcases eq_or_ne c 0 with rfl | c0
  · rw [e2, hc, map_zero, mul_zero]
  · rw [hc, pow_one, ← eq_div_iff ((_root_.map_ne_zero _).2 c0), ← map_div₀] at hc'
    rw [hc', Derivation.map_algebraMap]
theorem w410722 (h : v078632 D) {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (e : x ^ 8 + y ^ 8 = z ^ 8) :
    (∃ c, x = ι c * z) ∧ ∃ c, y = ι c * z := by
  have e' : (x / z) ^ 8 + (y / z) ^ 8 = 1 := by rw [div_pow, div_pow, ← add_div, e, div_self (pow_ne_zero 8 hz)]
  obtain ⟨c, hc⟩ := h.ker _ (v395425 h (div_ne_zero hy hz) e')
  obtain ⟨d, hd⟩ := h.ker _ (v395425 h (div_ne_zero hx hz) ((add_comm _ _).trans e'))
  exact ⟨⟨c, (div_eq_iff hz).1 hc⟩, d, (div_eq_iff hz).1 hd⟩
theorem w305835 (W : w376741.w208598) (h : v078632 D) {a : Fin 4 → F} (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hc : ∀ j, ¬ ∀ i, ∃ c, a i = ι c * a j) (h1 : a 0 ^ 8 ≠ a 1 ^ 8) (h2 : a 0 ^ 8 ≠ a 2 ^ 8)
    (h3 : a 0 ^ 8 + a 3 ^ 8 ≠ 0) : w376741.w897359 D a ∧ ∀ u, w877358 K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1 := by
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have z : ∀ {x y : F}, x = 0 → ∃ c, x = ι c * y := fun e => ⟨0, by simp [e]⟩
  have o : ∀ x : F, ∃ c, x = ι c * x := fun x => ⟨1, by simp⟩
  have h4 : a 3 ^ 8 ≠ a 2 ^ 8 := fun b => h1 (by linear_combination e - b)
  have h5 : a 3 ^ 8 ≠ a 1 ^ 8 := fun b => h2 (by linear_combination e - b)
  have w911673 : a 1 ^ 8 + a 2 ^ 8 ≠ 0 := e ▸ h3
  have ne : ∀ i, a i ≠ 0 := by
    refine four (fun b => ?_) (fun b => ?_) (fun b => ?_) fun b => ?_
    · obtain ⟨c1, c2⟩ := w410722 h (x := a 1) (y := a 2) (z := a 3) (fun c => h1 (by rw [b, c])) (fun c => h2 (by rw [b, c]))
        (fun c => h3 (by simp [b, c])) (by simpa [b] using e.symm)
      exact hc 3 (four (z b) c1 c2 (o _))
    · obtain ⟨c1, c2⟩ := w410722 h (x := a 0) (y := a 3) (z := a 2) (fun c => h1 (by rw [b, c])) (fun c => h5 (by rw [b, c]))
        (fun c => w911673 (by simp [b, c])) (by simpa [b] using e)
      exact hc 2 (four c1 (z b) (o _) c2)
    · obtain ⟨c1, c2⟩ := w410722 h (x := a 0) (y := a 3) (z := a 1) (fun c => h2 (by rw [b, c])) (fun c => h4 (by rw [b, c]))
        (fun c => w911673 (by simp [b, c])) (by simpa [b] using e)
      exact hc 1 (four c1 (o _) (z b) c2)
    · obtain ⟨c1, c2⟩ := w410722 h (x := a 1) (y := a 2) (z := a 0) (fun c => h5 (by rw [b, c])) (fun c => h4 (by rw [b, c]))
        (fun c => h3 (by simp [b, c])) (by simpa [b] using e.symm)
      exact hc 0 (four (o _) c1 c2 (z b))
  obtain ⟨w247127, -, w850106⟩ := W K F D ![1, -1, -1, 1] a h (fun i => ⟨by fin_cases i <;> simp, ne i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e) (fun i j hij b => by
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
      all_goals simp at b
      all_goals first | exact h1 (by linear_combination b) | exact h2 (by linear_combination b) | exact h3 (by linear_combination b) | exact h4 (by linear_combination b) | exact h5 (by linear_combination b) | exact w911673 (by linear_combination -b))
    (by_contra fun b => hc 0 fun i => by
      have w747348 : a 0 * D (a i) - a i * D (a 0) = 0 := by_contra fun c => b ⟨0, i, c⟩
      obtain ⟨c, hc⟩ := h.ker (a i / a 0) (by rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, w747348, mul_zero])
      exact ⟨c, (div_eq_iff (ne 0)).1 hc⟩)
  exact ⟨⟨e, ne, ⟨h1, h2, h3⟩, w247127⟩, w850106⟩
end

theorem w422250 : w454583 := by
  intro hG hW W hL hO L _ _ a hC hg e hc
  by_contra h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc' : ∀ j, ¬ ∀ i, ∃ c, a i = algebraMap ℂ L c * a j := fun j b => by
    choose c hc' using b
    exact hc ⟨a j, c, hc'⟩
  rcases hG ℂ L hC hg (w850500 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, w207706⟩
  · obtain ⟨D, u, hD, hu, b⟩ := hL ℂ L t hC ht
    obtain ⟨g, g1, g2⟩ := (w305835 W hD e hc' h1 h2 h3).2 u hu
    exact (b g g1).ne g2
  obtain ⟨φ⟩ := w808991
  obtain ⟨F, _, _, D, j, -, -, q, hj, -⟩ := hW 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 w207706
  obtain ⟨w087246, w105579, w358612⟩ := q rfl
  have inj := j.injective
  have w807418 : ∀ c, ∃ r, algebraMap (PadicAlgCl 2) F c = j (algebraMap ℂ L r) := fun c =>
    ⟨φ.symm c, by rw [hj]; simp⟩
  have S := (w305835 W w087246 (a := fun i => j (a i)) (by simpa using congrArg j e) (fun k b => hc' k fun i => by
      obtain ⟨c, hc⟩ := b i
      obtain ⟨r, hr⟩ := w807418 c
      exact ⟨r, inj (by rw [map_mul, ← hr]; exact hc)⟩)
    (fun b => h1 (inj (by simpa using b))) (fun b => h2 (inj (by simpa using b)))
    fun b => h3 (inj (by simpa using b))).1
  have w570428 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
    have := PadicAlgCl.norm_extends 2 (2 : ℚ_[2])
    have b := Padic.norm_p (p := 2)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at b
    rw [b] at this
    rw [one_div, ← this]; congr 1
  obtain ⟨σ, α, A, B, C, E, e0, e1, e2, w694113, w033666, w574061, w727708⟩ := hO _ F D _ 1 w570428 w087246 w105579 w358612 S
  have tm : ∀ i, w982453 (fun i => j (a i)) i = j (w982453 a i) := fun i => by fin_cases i <;> simp [w982453]
  have sq : ∀ i, w982453 a i ^ 2 = a i ^ 16 := fun i => by fin_cases i <;> simp [w982453] <;> ring
  have w022064 : ∀ {X : F} (i), (X ^ 8) ^ 2 = j (w982453 a i) ^ 2 → ∃ r, X = j r := fun {X} i b => by
    obtain ⟨c, hc⟩ := w959716 (K := PadicAlgCl 2) (x := X / j (a i)) (c := 1) (n := 16) (by norm_num) (by
      rw [div_pow, map_one, div_eq_one_iff_eq (pow_ne_zero _ (S.ne i)), ← map_pow, ← sq, map_pow, ← b]; ring)
    obtain ⟨r, hr⟩ := w807418 c
    exact ⟨algebraMap ℂ L r * a i, by rw [map_mul, ← hr, ← hc, div_mul_cancel₀ _ (S.ne i)]⟩
  rw [tm] at e1 e2 w694113 w033666
  obtain ⟨A, rfl⟩ := w022064 (X := A) (σ 0) (by rw [e1])
  obtain ⟨B, rfl⟩ := w022064 (X := B) (σ 1) (by rw [e2])
  obtain ⟨C, rfl⟩ := w022064 (X := C) (σ 2) (by rw [w694113, neg_sq])
  obtain ⟨E, rfl⟩ := w022064 (X := E) (σ 3) (by rw [w033666, neg_sq])
  obtain ⟨c, rfl⟩ := w959716 (K := PadicAlgCl 2) (c := 2) four_ne_zero (e0.trans (map_ofNat _ 2).symm)
  obtain ⟨r, hr⟩ := w807418 c
  rw [hr] at e0 w574061 w727708
  refine h4 ⟨σ, algebraMap ℂ L r, A, B, C, E, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_⟩ <;>
    simp only [map_pow, map_add, map_mul, map_neg, map_ofNat] <;> assumption

end w439130.w208215
