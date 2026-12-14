import P.M78183
import P.M52192

set_option autoImplicit false
noncomputable section
namespace w228282.w139439
open Filter Topology Matrix Complex w810138 w228282.w642562 NumberField w810138.w527224.I
open w810138.w468798 (w541248 sym w074208 w177209 w624951 w273579)
open w810138.w250134 (w377109 v436134 val w059768 v827334 w418758)
open w810138.w527224 (w590911 w488775 w022443 w364621 v132272 w965520 v074912)
open w810138.w527224.R (w809892)
variable {g r M m n : ℕ}

theorem v594145 {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem w476123 (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem w267958 {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : w488775 x A) (h' : w488775 y B) : w488775 (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem w863754 (R : Type) [NormedField R] : w488775 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem w210343 (w258653 : w781981) : ∃ K : ℕ, ∀ (T : w300491 (g + r)) (c P : ℝ), w869835 c T → 1 ≤ P → w488775 P (w040329 (v918804 T)) →
    (∀ i j, |(w833695 T i j).im| ≤ P) → w488775 (K * P) (w779923 T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w613553 g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h w047994 h1 h2 => ?_⟩
  have v : w488775 1 (w340883 T) := h.2.2.1
  have w := w267958 h1 v
  have x : w488775 (1 + Fintype.card (w613553 g) * (P * 1)) (I • v708981 (w340883 T) - v708981 (w040329 (v918804 T) * w340883 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [v708981] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := w267958 (A := _ᵀ) (fun i j => x j i) (w863754 ℂ)
  have y := w267958 (w267958 (A := _ᵀ) (fun i j => w j i) (w863754 ℝ)) v
  have y' := w267958 (w267958 (A := _ᵀ) (fun i j => v j i) (w863754 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left w047994 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans w047994)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans w047994)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : w599178 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(w258653 g r T h.1).2.2.1]
  intro i j
  rw [v602622, w683382, reindex_apply, submatrix_apply]
  generalize (w694113 g r).symm i = a, (w694113 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem w983263 {I : w611616 g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : w588642 I c₀ T T' s) (j) : cond j T' T ∈ w982834 g r ∧
    w228282.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.v343061 (w228282.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem w365333 (w079641 : v972529) (w969539 : w645496.w172155) (w120277 : w645496.w557516) (f2 : w230523.w367924) (c1 : w230523.v739701) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981)
    (w021248 : w363719) (w747348 : w971503) {c 𝒯} (w113447 : w767388 g M c 𝒯) (b : w521616 g r M 𝒯) (lc : w603488 (g + g) M) :
    ∃ C e : ℕ, ∀ (I : w611616 g r M m) c₀ T T' (s : Fin m → ℂ) (k : w870640) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      w588642 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, w117227 (w902915 ⊥ (w228578 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : w467740 (g + r), w419489 α ∧ w488775 P (w779923 (v089970 α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := w120277 g M c 𝒯 w113447.base w113447.red.1
  obtain ⟨w853032, h1⟩ := exists_nat_ge C1
  obtain ⟨w171972, H2⟩ := w609506 b w113447.base.card
  obtain ⟨K, w678707⟩ := w210343 (g := g) (r := r) w258653
  obtain ⟨e, w891873⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (w747348 g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 (g + g) (r + r) M × w247873 (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (w853032 + w171972 + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h w109557 hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have w321856 : ∀ j c, w228282.co M (cond j T' T) c = w228282.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (w983263 h j).2.2 c, F.v343061, ← mul_assoc,
        div_mul_cancel₀ _ w109557, mul_div_cancel₀ _ (w983263 h j).2.1]
  have n0 := fun j => div_ne_zero (w983263 h j).2.1 w109557
  have w926895 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have w465394 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : w247873 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := w230523.w281285 c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, w570428⟩ := w891873 (w228578 T T') k (fun i => a i.1 / a i.2) ⟨((w021248 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, w228282.co M (w228578 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (w321856 false _) (w321856 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [w022064, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (v594145 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, w570428.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (w853032 + w171972 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := w983263 h j
    replace w321856 := w321856 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 w321856 n0
    have nu : ∀ c, w814753 M (v918804 T₀) c = _ := fun c => (((w747348 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (w321856 _)
    obtain ⟨α, a1, a2⟩ := (w894543 g r).2.2.2.2.2.2 c w113447.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, w560602⟩ := w672237 w079641 w066881 w894543 a1 t1
    obtain ⟨w674330, w399631⟩ := (w969539 g γ (v918804 T₀)).2 M c 𝒯 k w113447.base w113447.w441847.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : w642562.w882505 M ∈ k), fun c c' => by
      rw [v455516, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have w747348 := H1 _ k η (a3 ▸ a2.2.1) w674330 (w399631 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have w583709 := H2 T₀ t1 (w228282.co M T₀ · ≠ 0) E w465394 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [w321856 c, w321856 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (w321856 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at w747348
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans w465394)
    have : 0 ≤ w853032 * E := by positivity
    have : 0 ≤ w171972 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (w678707 _ c ((w853032 + w171972 + 1) * E) a2 (by linarith) (fun i j => (w747348 i j).trans (by linarith))
      (fun i j => w560602 i j ▸ (w583709 i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : w377109 T →+* ℂ} {I : w611616 g r M m} {t : w642718 g r M}

theorem w221882 [IsAlgClosed L] (p1 : w250134.w047994) (h3 : w250134.w478572) (w463224 : v827334 S X Z T ξ ev N) (φ : w377109 T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : w022443 W (w364621 fun i => val φ (T i))) : ∃ (k : w870640) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, w087246, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [w364621]
  have w573381 : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [w250134.v939105 φ (natCast_mem _ N) (w018520 w463224 i), w250134.v009364]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, w560602⟩ := h3 _ L T w463224.basis _ (w463224.hs i).1
    have w531508 := w527224.R.w766869 φ (w463224.hs i).w564880 (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, w573381] at w531508
    have := w994896.w680485 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (w560602 _ _ (one_le_pow₀ one_le_two) (w463224.hs i) k)).1) _ w531508
    exact ⟨this.1, this.2.trans (a2 ▸ w527224.R.w242273 w463224 i)⟩
  obtain ⟨k, w456038, w475049, w303567⟩ := w994896.w429451 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast w463224.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, w456038, by simpa using w475049, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (w303567 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨w303567 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have w743629 : ∀ x ∈ w377109 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [w250134.w273828 _ hx, w250134.w273828 _ hx]; rfl
  have w747348 := (w463224.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [w743629 _ (w250134.w113124 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [w743629 _ (w463224.hs _).w564880, w573381] at w747348
  have w583709 := w476123 X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (w747348.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem w819266 (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ w377109 T) (φ : w377109 T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → w377109 T using a1
  have K : ∀ a b : w377109 T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [w250134.v013988]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨w087246, w105579, w358612, h1, h2, h3, h4, q⟩ := h
    exact ⟨w087246, w105579, w358612, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem w305471 (D : w063846 I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ w527224.I.w703009 T ξ,
    MvPolynomial.eval p.1 (w965520 (v132272 J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (w965520 (v132272 J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (w953189 J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := w018520 D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [w473073, map_mul, MvPolynomial.aeval_X, e, w250134.v939105 φ (a1 _) (w250134.w713358 _ a1 Q), w250134.w921950 φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨w819266 D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have w669257 := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [w364621] using norm_le_pi_norm (w364621 fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (w995734 D.mod φ (Real.one_le_exp w669257) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp w669257) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem w749432 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : w467740 G →* R),
    ∀ γ, f γ = 1 → w217070 32 γ.1 1 :=
  ⟨_, _, inferInstance, (w994896.w687699 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    w994896.w545402.2 (h.trans (map_one _).symm)⟩

theorem v569708 (w079641 : v972529) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (c0 : w468798.v458626) (ci : w468798.w218678) (c2 : w468798.w817818) (w066881 : w867821)
    (w894543 : w907858) (w021248 : w363719) (w747348 : w971503) {𝒯} (b : w521616 g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : w467740 (w354531 g r) →* R} (hf : ∀ γ, f γ = 1 → w217070 32 γ.1 1) {X a : ℕ} {I : w611616 g r M m} {c₀ h}
    {Q : w273579 (Option (Fin n)) (Fin m)} {𝒟} (w358612 : Q.h = h ^ (a + 1)) (w862949 : ∀ k, (Q.P k).natDegree ≤ X) (B : w328365 Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', w588642 I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : w588642 I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (w467740 (w354531 g r)))
      (ρ : Bool → Γ →* w467740 (g + r)),
      w468798.w925139 h 𝒮 Γ ∧ IsConnected 𝒮 ∧ w527224.w080832 (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = w496204 (ρ false γ).1 (ρ true γ).1 ∧ w217070 4 γ.1.1 1 ∧ ∀ j, v568754 M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = w228578 (w210497 false p.2.1) (w210497 true p.2.1) ∧
        w588642 I c₀ (w210497 false p.2.1) (w210497 true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ w210497 false p.2.1 = T ∧ w210497 true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, w207706⟩ := w263080 w079641 w367541 w066881 w894543 w021248 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, w588642 I c₀ T T' s → ∀ j, w662836 {v | sym v ∈ w982834 g r} (fun v => w228282.co M (sym v)) (none, c₀)
      (w074208 (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := w983263 h j
    rwa [← w809892 this.1.1] at this
  obtain ⟨c, tr⟩ := v738330 (w317477 w079641 w367541 w030712 w066881 w894543 w747348 b) c0 ci w266215 B w358612 w535672 (π := fun v j => w074208 (w210497 j v))
    (continuous_pi fun j => w136856 _) (fun v => funext fun j => by rw [w630246 w367541, ((w367541 _).2.1 _).1]) φ w207706
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, v463679 fun j => w074208 (cond j T' T), s) ∈ w649985 _ _ _ v463679 h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, w731638⟩ := v036057 c2 w266215 c tr f (N := X ^ m) (fun w => (w312980 Q w862949 w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [w358612, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → w457624 g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := w630246 w367541 fun j => w074208 (cond j T' T)
  refine ⟨_, Γ, fun j => (w457624 g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, w731638, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (w809892 h2.1.1), (e0 true).trans (w809892 h2.2.1.1), rfl⟩
  · have e : γ.1.1 = w496204 (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : w217070 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := w510501 ((congrArg (w217070 32 · 1) e).mp k)
    exact ⟨e, w994896.w217210.v873494 k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, w630246 w367541, w484582 w367541, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem w575418 (w079641 : v972529) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (c0 : w468798.v458626) (ci : w468798.w218678) (c2 : w468798.w817818) (p1 : w250134.w047994)
    (w541791 : w250134.w745613) (h3 : w250134.w478572) (dq : w527224.w721935) (re : w527224.w243048) (w228561 : w527224.w588512) (op : w527224.w971083) (w969539 : w645496.w172155) (w120277 : w645496.w557516)
    (f2 : w230523.w367924) (c1 : w230523.v739701) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w021248 : w363719) (w747348 : w971503) (w841755 : w701186)
    (gc : w475022) (cl : w473844) : w655999 := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, w113447, hT⟩ := lv g (.inl rfl)
  have b := w841755 g r M c' 𝒯 w113447
  obtain ⟨𝔭, -, hp⟩ := (w743280 g r).2.1
  obtain ⟨C, C', C0, lo⟩ := v746011 (m := m) w894543 w747348 b hT
  obtain ⟨w171972, w731930⟩ := both (m := m) b hT
  obtain ⟨w534748, e, ar⟩ := w365333 (m := m) w079641 w969539 w120277 f2 c1 w066881 w894543 w258653 w021248 w747348 w113447 b lc
  obtain ⟨e', he⟩ := w527224.R.w252309 m 0 w534748
  choose 𝓔 w926895 E2 using v294300 dq (Y := w982834 g r) (θ := w228282.co M) (ζ := w642562.w882505 M)
    (O := fun x => (w982834 g r).Nonempty ∧ w932892 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 w113447 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M w113447.w441847.1 w113447.w670872 σ (by
        rw [w954241.w317357, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨w229224, R⟩ := re m
  obtain ⟨c, Eq⟩ := w228561 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((w953189 (MvPolynomial.X (none : Option (w247873 g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => w953189 f))
  obtain ⟨R', _, _, f, hf⟩ := w749432 (w354531 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * w229224 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D w156992 w512847 => ?_⟩
  have w838305 := D.two
  have w097175 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := w018520 D.mod
  have w395471 := w156992.2.2.2.2.1
  obtain ⟨w223984, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self w838305).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : w247873 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (w838305.trans xl) xl
    (pow_mul X _ w229224 ▸ (w097175 (by omega)).trans w512847) _ (w100780 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, w087246, w105579, w358612, w862949, w343697, w330112⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le w838305 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      w242273 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have w972207 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) w838305
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have w622047 := fun Y (h : X ^ (c + 1) ≤ Y) => ((w418758.X 0).mul w105579).mono (w972207.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, w962180⟩ := w305471 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, w624511, w886459, w407511, w215507⟩ := v569708 w079641 w367541 w266215 w030712 c0 ci c2 w066881 w894543 w021248 w747348 b hf w358612 w862949 (v072991 w541791 op D.mod
    (fun φ i => w343697 φ i _ (by simp [w250134.v939105 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := w113447.w441847.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ w223984 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w113447.w441847.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, w395471,
          w642562.w882505, w954241.w118667, sub_eq_zero]
        convert w994896.w158689 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, w570428, -⟩ := w962180 p hp.2 h
      choose U u1 w780697 w991243 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← w926895 _ _ (w983263 w156992 j).1 (w983263 w156992 j).2.1 f hf, (w983263 w156992 j).2.2, ← w395471]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [w250134.w921950 φ a1, ← funext h2, w250134.v767216, MvPolynomial.aeval_rename] at this
        rw [← this, ← w395471, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, w156992.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, w490815, -⟩ := v022429 n1 C0 w570428 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (w490815 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (w490815 _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, w780697 _, w780697 _, hp.1.trans w395471, fun c =>
        ⟨(congrFun (w991243 false) c).symm, (congrFun (w991243 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.w362701 i).symm⟩ (fun h => w087246 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (w622047 Z ((w097175 (by omega)).trans w512847)) ((w473073 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) w156992
  clear R w223984 y2 w926895 E2 hk Eq w343697
  replace w962180 := fun p hp => w962180 _ (w407511 p hp).1.2 (s1.mem p hp).1
  have w525304 : ∀ j (v : w541248 (w354531 g r)), cond j (w210497 true v) (w210497 false v) = w210497 j v := fun j v => j.rec rfl rfl
  have w934057 := fun p hp j => w525304 j _ ▸ w983263 (w407511 p hp).2.2 j
  have w468464 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 w838305
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨w087246, ⟨size p1 (w100780 (w622047 _ le_rfl) _) (le_trans ?_ (w097175 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(w407511 p hp).2.1 ▸ ((w021248 g r g r).1 _ _).1.2 ⟨(w934057 p hp _).1, (w934057 p hp _).1⟩, (w407511 p hp).2.1⟩,
    fun γ => ⟨(w886459 γ).1, (w886459 γ).2.1, fun j => ((b.mem _).1 ((w886459 γ).2.2 j).1).1⟩, fun w => (w624511 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self w838305).le).trans
        ((pow_add _ _ _).ge.trans (w097175 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (w934057 p hp j).1
      (w962180 p hp).1 (w962180 p hp).2.1 (one hR) ((w962180 p hp).2.2 R hR hw).1 (w934057 p hp j).2.1 (w934057 p hp j).2.2 ?_,
    ⟨w171972 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (w731930 I C X t _ _ _ j _ _ (w934057 p hp j).1 (w962180 p hp).1 C0
      (w962180 p hp).2.1 (one hR) ((w962180 p hp).2.2 R hR hw).1 (w934057 p hp j).2.1 (w934057 p hp j).2.2
      (((w962180 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (w886459 γ).2.2 j, fun p hp => ⟨(w407511 p hp).2.2, (w407511 p hp).1.2⟩, w330112⟩, w215507⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self w838305).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self w838305).le).trans ((pow_succ _ _).ge.trans
      (w097175 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, w694113, w033666⟩ := w407511 p hp
    obtain ⟨k, d, w456038, w475049, w303567, w824431⟩ := w221882 p1 h3 D.mod φ hW (e1 ▸ h)
    have w106960 := (pow_one X).ge.trans (w097175 (by omega))
    have w352017 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, w080042⟩ := ar I c₀ _ _ _ k d _ _ w033666 w303567 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ w824431 i) (he X _ _ W w838305 w106960 hW w475049).2
    simp only [w525304] at w080042
    refine ⟨⟨N', w694113 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ w352017 (by omega)))⟩, fun j =>
      (w080042 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ w352017 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end w228282.w139439
