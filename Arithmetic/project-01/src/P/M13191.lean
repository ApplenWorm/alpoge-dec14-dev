import Mathlib
import P.M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.S.w107968

open w211692.S

noncomputable section

theorem w863643 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem w015032 {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (w733392.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have w860464 : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [w733392.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, w863643, smul_eq_mul]
  field_simp
  ring

theorem w700523 {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, w863643]
  simp

theorem w206671 : w211692.S.w814773 := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, w863643, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have w713276 : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h w713276
  · exact sub_eq_zero.1 h

theorem w490687 : w211692.S.w150538 := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem w498890 : w211692.S.w972810 := by
  intro K _ _ t s r hs
  simp [w320233, Matrix.det_fin_three]
  field_simp
  ring

theorem w861428 : w211692.S.w785754 := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [w330925, w320233, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem w351563 : w211692.S.w706991 := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem w638926 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : w246811 D L lam f = lam (D (f : F)) :=
  rfl

theorem w916833 : w211692.S.w195563 := by
  intro C F _ _ _ D w441061 L ⟨f, w524057, hf⟩
  constructor
  · obtain ⟨lam, w605702⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => w605702 ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, w524057⟩) h0
    simpa [w638926] using h1
  · intro g hg
    have w105040 : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [w638926] at h1
    obtain ⟨c, hc⟩ := w441061 g w105040
    exact ⟨c, Subtype.ext hc⟩

theorem w492666 {R : Type} [CommRing R] (p : Fin 3 → R) :
    w773585 p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [w773585, w059037, Pi.single_apply]

theorem w850775 : w211692.S.w111372 := by
  intro C K _ _ _ _ t l s r δ δ' hs w308160 w239942
  have w591485 : l - 1 ≠ 0 := sub_ne_zero.2 w239942
  have ha := w015032 δ l w308160 w239942
  have ha' := w015032 δ' l w308160 w239942
  ext j
  fin_cases j <;> simp [omega, w059037, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, w863643, w700523,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [w733392.a] <;> field_simp <;> ring

theorem w797108 : w211692.S.w298171 := by
  intro C K _ _ _ _ t l s r δ hs w308160 w239942
  have w591485 : l - 1 ≠ 0 := sub_ne_zero.2 w239942
  rw [w492666]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w320233, w733392.M.w934579, w733392.M.w279570, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, w863643, w700523,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [w733392.a]) <;> (try field_simp) <;> ring

theorem w252536 : w211692.S.w343367 := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 w254759 w574193 h12
  have w331640 := w206671 C F D t P Q R e0 hQR hP hQ hR h0
  have w387653 := w206671 C F D t P Q R e1 hQR hP hQ hR h1
  have w731121 := w206671 C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm w254759)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm w574193)
  have w579066 : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have w411156 : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 w254759)
    linear_combination h4
  have w311232 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 w574193)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination w411156 - w311232
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -w411156 / 3
  have w924505 : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : w938367 e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold w938367 w086096; ring
  have w239942 : w938367 e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : w733392.a (w938367 e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold w733392.a; rw [w239942, hl]; field_simp
  have hr : w475209 P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold w475209 w086096; rw [hl]; ring
  have hs : w086096 e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := w239942
    rw [h, sub_self] at h3
    exact div_ne_zero w579066 u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, w863643, w700523,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, w331640, w387653, w731121, hP]
    field_simp
    subst hsum
    subst w924505
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, w863643, w700523,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, w331640, w387653, w731121, hP]
    field_simp
    subst hsum
    subst w924505
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, w863643, w700523,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, w331640, w387653, w731121, hP]
    field_simp
    subst hsum
    subst w924505
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold w560522
    rw [w239942, hl]
    field_simp
    subst hsum
    subst w924505
    subst hQe
    ring

theorem w604793 {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : v857391 C A ≤ v857391 C B := by
  unfold v857391
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem w052068 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (w308160 : l ≠ 0) (w239942 : l ≠ 1) (S : Subalgebra C E) (hx : w560522 l ∈ S) : IsAlgebraic S l := by
  have w591485 : l - 1 ≠ 0 := sub_ne_zero.2 w239942
  let w394176 : S := ⟨w560522 l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C w394176 * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - w560522 l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold w560522
    field_simp
    ring

theorem w050581 {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem w675541 : w211692.S.w394969 := by
  intro C F _ _ _ _ ι _ t l s r x w308160 w239942 hx
  have w246520 : v857391 C (Set.range l) ≤ v857391 C (Set.range x) := by
    apply w604793
    rintro _ ⟨i, rfl⟩
    exact w052068 (w308160 i) (w239942 i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : v857391 C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (w050581 s)
  have hr : v857391 C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (w050581 r)
  unfold v857391 at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem w492638 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have w999239 : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [w999239]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have w469865 : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [w469865]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem w669539 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem w543474 (w310858 : w211692.S.w385055) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : v857391 C (φ '' S) = v857391 C S := by
  have h := w310858 C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem w750243 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let w763186 : Algebra.adjoin C G := ⟨s, hs⟩
    let w810203 : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C w763186 * Polynomial.X - Polynomial.C w810203, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C w763186 * Polynomial.X - Polynomial.C w810203).coeff 1 = w763186 := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [w763186] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem w343384 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem w871062 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((w733392.a x : K) : E) = w733392.a (x : E) := by
  show K.val (w733392.a x) = w733392.a (K.val x)
  simp only [w733392.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem w474763 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : w560522 y ∈ K := by
  have w907341 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold w560522
  exact div_mem (mul_mem w907341 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem w452481 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem w809364 (w477685 : w211692.S.w537287) (w310858 : w211692.S.w385055) : w211692.S.w093124 := by
  intro C F _ _ _ _ _ D w441061 ι _ _ t P Q R w378312 hQR w092302
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    w492638 _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', w501670, w774494⟩ := w477685 C F E D w441061
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let w735378 : ι → E := fun i => algebraMap F E (t i)
  let w218171 : ι → E := fun i => algebraMap F E (P i)
  let w753096 : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let w085608 : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -w085608 i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have w029106 : ∀ i, algebraMap E (AlgebraicClosure F) (w085608 i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, w085608 i ^ 3 - 3 * w753096 i * w085608 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, w753096, RE, hA, w029106]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * w753096 i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, w753096, RE, hA, hf1]
    exact (he i).2.1
  have w009678 : ∀ i, f2 i ^ 3 - 3 * w753096 i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, w753096, RE, hA,
      w029106, hf1, f2]
    exact (he i).2.2.1
  have w682478 : ∀ i, w085608 i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [w029106, hf1] at h2)
  have w553892 : ∀ i, w085608 i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, w029106, hf1] at h2
    exact h2)
  have w352185 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, w029106, hf1] at h2
    exact h2)
  have w333254 : ∀ i, w753096 i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have w640914 : ∀ i, D' (w218171 i) = D' (w735378 i) * (w218171 i ^ 2 - w753096 i) ∧
      D' (w753096 i) = D' (w735378 i) * (4 * (w218171 i * w753096 i - RE i)) ∧
      D' (RE i) = D' (w735378 i) * (6 * (w218171 i * RE i - w753096 i ^ 2)) := by
    intro i
    simp only [w218171, w753096, RE, w735378, w501670, (w092302 i).1, (w092302 i).2.1, (w092302 i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have w138655 : ∀ i, D' (w735378 i) ≠ 0 := fun i h => w378312 i ((algebraMap F E).injective (by
    rw [map_zero, ← w501670]; exact h))
  let s : ι → E := fun i => w086096 (w085608 i) (f1 i)
  let l : ι → E := fun i => w938367 (w085608 i) (f1 i) (f2 i)
  let r : ι → E := fun i => w475209 (w218171 i) (w085608 i) (f1 i) (f2 i)
  have hb := fun i => w252536 C E D' (w735378 i) (w218171 i) (w753096 i) (RE i) (w085608 i) (f1 i) (f2 i) (w333254 i)
    (w640914 i).1 (w640914 i).2.1 (w640914 i).2.2 (hc0 i) (hc1 i) (w009678 i) (w682478 i) (w553892 i) (w352185 i)

  let G : Set E := Set.range w735378 ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have w447676 : ∀ i, w735378 i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have w189685 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have w086263 : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have w278316 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let w975244 : ι → K := fun i => ⟨w735378 i, w447676 i⟩
  let w988597 : ι → K := fun i => ⟨l i, w189685 i⟩
  let w821985 : ι → K := fun i => ⟨s i, w086263 i⟩
  let w609710 : ι → K := fun i => ⟨r i, w278316 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have w682118 := w916833 C E D' w774494 K ⟨w735378 i0, w447676 i0, w138655 i0⟩
  have w202630 : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := w669539 y halg
    exact hy (D'.map_algebraMap c)
  have w785565 : ∀ i, D' (l i) ≠ 0 := fun i h => w138655 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have w402888 : ∀ i, ((w733392.a (w988597 i) : K) : E) = w733392.a (l i) := fun i => w871062 K (w988597 i)
  have hxE : ∀ i, φ (w178212 Q R i) = w560522 (l i) := fun i => by
    rw [hφ]
    simp only [w178212, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, w975244, w988597, w821985, w609710,
    Set.range (fun lam : E →ₗ[K] K => w246811 D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact w202630 (w735378 i) (w138655 i) (halg.algHom K.val)
    · intro i halg
      exact w202630 (l i) (w785565 i) (halg.algHom K.val)
    · exact w452481 G ((((Set.finite_range w735378).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (w735378 i) = ((w733392.a (w988597 i) * w821985 i : K) : E) * D' (l i) := by
          push_cast [w402888]
          exact (hb i).2.2.2.1
        calc w246811 D' K lam (w975244 i) = lam (D' (w735378 i)) := rfl
          _ = lam (((w733392.a (w988597 i) * w821985 i : K) : E) * D' (l i)) := by rw [e1]
          _ = w733392.a (w988597 i) * w821985 i * w246811 D' K lam (w988597 i) := w343384 K lam _ _
      · have e1 : D' (s i) = ((-2 * w733392.a (w988597 i) * w609710 i * w821985 i : K) : E) * D' (l i) := by
          push_cast [w402888]
          exact (hb i).2.2.2.2.1
        calc w246811 D' K lam (w821985 i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * w733392.a (w988597 i) * w609710 i * w821985 i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * w733392.a (w988597 i) * w609710 i * w821985 i * w246811 D' K lam (w988597 i) := w343384 K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + w733392.a (w988597 i) * w609710 i ^ 2) : K) : E) * D' (l i) := by
          push_cast [w402888]
          exact (hb i).2.2.2.2.2.1
        calc w246811 D' K lam (w609710 i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + w733392.a (w988597 i) * w609710 i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + w733392.a (w988597 i) * w609710 i ^ 2) * w246811 D' K lam (w988597 i) := w343384 K lam _ _
    · obtain ⟨lam, w605702⟩ := w682118.1
      exact ⟨_, ⟨lam, rfl⟩, w605702⟩
    · intro f hf
      exact w682118.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have w972167 := w675541 C E ι w735378 l s r (fun i => φ (w178212 Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : v857391 C (Set.univ : Set K) = v857391 C (K : Set E) := by
      rw [← w543474 w310858 K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : v857391 C (K : Set E) ≤ v857391 C G :=
      w604793 _ _ (fun y hy => w750243 G y hy)
    have h3 : Set.range w735378 = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (w178212 Q R i)) = φ '' Set.range (w178212 Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc v857391 C (K : Set E) ≤ v857391 C G := h2
      _ ≤ v857391 C (Set.range w735378) + v857391 C (Set.range (fun i => φ (w178212 Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := w972167
      _ = _ := by rw [h3, h4, w543474 w310858, w543474 w310858]
  · intro i k
    calc v857391 C ({w975244 i, w975244 k} : Set K) = v857391 C (K.val '' {w975244 i, w975244 k}) := (w543474 w310858 K.val _).symm
      _ = v857391 C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = v857391 C ({t i, t k} : Set F) := w543474 w310858 φ _
  · intro i k
    calc v857391 C ({w178212 Q R i, w178212 Q R k} : Set F)
        = v857391 C (φ '' {w178212 Q R i, w178212 Q R k}) := (w543474 w310858 φ _).symm
      _ = v857391 C ({w560522 (l i), w560522 (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ v857391 C ({l i, l k} : Set E) := by
          apply w604793
          intro a ha
          apply w750243
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact w474763 _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact w474763 _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = v857391 C (K.val '' {w988597 i, w988597 k}) := by rw [Set.image_pair]; rfl
      _ = v857391 C ({w988597 i, w988597 k} : Set K) := w543474 w310858 K.val _

end

end w211692.S.w107968
