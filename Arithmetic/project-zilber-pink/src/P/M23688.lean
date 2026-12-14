import P.M83276

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w116567
open Matrix Polynomial w581521.L
open w692049 (w277309 w962158)
open w926680 (w871141)
open w608183 (Val w779333)
variable {n : ℕ}

theorem v467982 {M B : w427199 n ℚ} {P : ℂ[X]} (h : aeval (w871141 M) P = w871141 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show w871141 (M ^ k) = w871141 M ^ k from map_pow w957787 M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem w883369 {A : w427199 n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (w871141 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := v236714 ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (w350803 A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply w957787 A _).trans (by rw [minpoly.aeval, map_zero])
theorem v418731 {A B : w427199 n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, w459056⟩ := w883369 a
  obtain ⟨T, w908345, eT⟩ := w883369 b
  obtain ⟨s1, s2⟩ := w891608 w459056
  obtain ⟨t1, t2⟩ := w891608 eT
  obtain ⟨_, w456038, w475049⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS w908345) (Nat.mul_le_mul cS w908345)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 w456038
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (w475049 (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), v467982 (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, w957932 S (w871141 A) q.1 * w957932 T (w871141 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => w957932 S (w871141 A) z * w957932 T (w871141 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : w871141 B * (w957932 S (w871141 A) q.1 * w957932 T (w871141 B) q.2) = q.2 • (w957932 S (w871141 A) q.1 * w957932 T (w871141 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (w871141 B) (c.symm.map w957787), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show w871141 (A + (k : ℚ) • B) = w871141 A + w871141 ((k : ℚ) • B) from map_add w957787 _ _, w456014, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
theorem den (o : D.w668408 𝔱 x) {δ : w427199 D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : w962158 N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.v699124 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : w343542 δ *ᵥ x = x := sub_eq_zero.1 (v286093.w211200 ((w343542 δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((w506176 δ a).trans (congrArg w729349 ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := v939934 o.1 h.1 u (by rw [w381899 h, f]) N
  obtain ⟨g, G, e⟩ := w296223 (eA ▸ (Matrix.isIntegral A).map w629949) s b
  obtain ⟨k, K, r, e'⟩ := G.v485831 N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.w739387 p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, w684624 (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ w684624 a := fun a => by
    rw [v286093.w680328, ← eA]
    exact congrArg (· *ᵥ w684624 a) (aeval_algHom_apply w629949 A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ w684624 a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * w825663 D.L ℚ = w825663 D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * w825663 D.L ℚ), ← i, ← mul_assoc, w954675.w825663 h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, w814766, v179057 a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem w833695 (o : D.w668408 𝔱 x) (ce : D.w481399 𝔱 = 𝔱) {b : w295602 D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (w729349 b)) (ad D.L ℝ x) := by
    have := w343292 (L := D.L) x (w729349 b)
    rw [w796401.1 (w663332 (ce.ge m)) x o.2.2, w611040] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine w731921 (R' := -ad D.L ℝ (w729349 b)) (v286093.w716345 o.1) ?_ ?_ <;> rw [← w691207]
  · rw [w063846.w569409, mul_neg, neg_mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem v833724 (w293067 : w883958) (w222901 : w112019) : w878625 := fun D => by
  obtain ⟨c, PP, c0, R⟩ := w293067 D
  choose C hC using fun P => w234091.w006108.w120055 (D := D) w222901 P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize w512847 : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h w807418 fx => ?_⟩
  obtain ⟨d₁, b₁, w396367⟩ := den o h w807418 fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have w109143 := ((w229411 D 3).1 γ).1 hγ |>.1
  have w962180 := (v286093.v159054 w229411 w748808 w109143 (w115923 o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r w962180 (v286093.w497516 w109143 w396367)
  have w085426 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => w860166.1 (ce.ge q) a p
  have gi : ∀ y, w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (w619373 γ).2).trans (one_mulVec y)
  have tm : ∀ w, w684624 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [v286093.w680328, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : w295602 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (w684624 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s w887069 ih =>
      obtain ⟨w, w202979, w661122⟩ := ih
      obtain ⟨k, w601501, w075445⟩ := v418731 (sub_eq_zero.1 (by rw [← w343292, w085426 _ (tm w) _ (tm (Pi.single j 1)), w611040])) (w833695 o ce (tm w))
        (w833695 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem w887069, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (w202979 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast w601501) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show w684624 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = w684624 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • w684624 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [w684624, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          w512220, w758509]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨w075445, fun i p => Algebra.adjoin_singleton_le ?_ (w661122 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ w075445 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, w202979, w661122⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga w661122
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} := fun b p => gi b ▸ w234091.w006108.w487574 pj w962180
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)}).toSubmodule.comap (w447472 D.L ℚ ∘ₗ (w430843 γ⁻¹).mulVecLin))
    (fun j => by have := w661122 j (Finset.mem_univ j); rwa [v286093.w680328] at this) ⟨b, p, rfl⟩
  have zc : w629949 (ad D.L ℤ a) = ad D.L ℚ (w684624 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := w296223 (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map w629949) (w833695 o ce ta) fun z u ne e => by
    rw [show w871141 (ad D.L ℚ (w684624 a)) = ad D.L ℂ fun i => a i by ext i j; simp [w871141, ad, w684624, Matrix.sum_apply]] at e
    have e' : w656176 ℂ γ *ᵥ _ = w656176 ℂ γ *ᵥ _ := congrArg (w656176 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, w787498 w109143, ← mulVec_mulVec, mulVec_smul, show w656176 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (w605760 (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using w202979 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (w619373 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.v485831 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.w739387 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have w560602 := Nat.pow_pos (n := 2) w396367.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← w512847]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨w085426 _ ta b, fun z => ce.le (w860166.2 fun y p => ?_)⟩, al b⟩, ⟨F.w097175, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (w684624 a)) q = ad D.L ℚ y := e
    have a1 := ev ((w085426 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (w567354 y))
    · rw [a2, h0, zero_smul]
    · rw [w611040, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply w629949 _ _).symm.trans (Eq.trans ?_ (map_zero w629949).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.w022064 z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end w581521.w248003.w116567
