import P.M39928

set_option autoImplicit false
noncomputable section
namespace w581521.W.w650980
open MvPolynomial Matrix Pointwise
open w810138.F (w340002)

abbrev w599178 := Submodule w340002 ℂ
def V {κ : Type} (t : κ → ℂ) : w599178 := Submodule.span w340002 (insert 1 (Set.range t))
def v657442 (z : ℂ) : w599178 := Submodule.span w340002 {z}
theorem w985628 (z w : ℂ) : v657442 (z * w) = v657442 z * v657442 w := by
  rw [v657442, v657442, v657442, Submodule.span_mul_span, Set.singleton_mul_singleton]
theorem w225901 {z : ℂ} {U : w599178} : v657442 z ≤ U ↔ z ∈ U := by
  exact Submodule.span_singleton_le_iff_mem _ _
theorem w183530 (z : ℂ) (n : ℕ) : v657442 (z ^ n) = v657442 z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; rfl
  | succ n ih => rw [pow_succ, pow_succ, w985628, ih]
theorem w857491 {U : w599178} (h : 1 ∈ U) {a b : ℕ} (hab : a ≤ b) : U ^ a ≤ U ^ b := by
  exact pow_le_pow_right' (Submodule.one_le.2 h) hab
theorem v841465 {κ : Type} (t : κ → ℂ) : 1 ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert _ _)
theorem w433480 {κ : Type} (t : κ → ℂ) (i : κ) : t i ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
theorem v459462 {ι : Type} (U : w599178) (s : Finset ι) (f : ι → ℂ) (d : ι → ℕ) (h : ∀ i ∈ s, f i ∈ U ^ d i) :
    ∏ i ∈ s, f i ∈ U ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : w599178))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem v049065 {κ : Type} (t : κ → ℂ) (D : ℕ) (p : MvPolynomial κ ℂ) (h : p.totalDegree ≤ D) (hc : ∀ μ, p.coeff μ ∈ w340002) :
    eval t p ∈ V t ^ D := by
  rw [eval_eq]
  refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (⟨_, hc μ⟩ : w340002) ?_
  exact w857491 (v841465 t) ((le_totalDegree hμ).trans h)
    (v459462 _ _ _ μ fun i _ => Submodule.pow_mem_pow _ (w433480 t i) _)
theorem v850030 {κ : Type} (t : κ → ℂ) (D : ℕ) (c : ℂ) (h : c ∈ V t ^ D) :
    ∃ p : MvPolynomial κ w340002, p.totalDegree ≤ D ∧ aeval t p = c := by
  let T : ℕ → w599178 := fun D => (restrictTotalDegree κ w340002 D).map (aeval t : MvPolynomial κ w340002 →ₐ[w340002] ℂ).toLinearMap
  have h1 : V t ≤ T 1 := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    · exact ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp), aeval_X t i⟩)
  have h2 : ∀ D, V t ^ D ≤ T D := fun D => by
    induction D with
    | zero => rw [pow_zero, Submodule.one_le]; exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    | succ D ih =>
      rw [pow_succ, Submodule.mul_le]
      intro m hm n hn
      obtain ⟨p, hp, rfl⟩ := ih hm
      obtain ⟨q, hq, rfl⟩ := h1 hn
      exact ⟨p * q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans (add_le_add
        ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))), map_mul (aeval t) p q⟩
  obtain ⟨p, hp, e⟩ := h2 D h
  exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, e⟩

def w527098 (W : w599178) (Q : ℕ) (f : ℂ) : Prop := ∃ G : Polynomial ℂ, G ≠ 0 ∧ G.natDegree ≤ Q ∧ (∀ m, G.coeff m ∈ W) ∧ G.eval f = 0
theorem w041353 {κ : Type} (t : κ → ℂ) (Q : ℕ) (f : ℂ) : w816339 Q t f ↔ w527098 (V t ^ Q) Q f := by
  constructor
  · rintro ⟨R, h0, h1, h2, h3⟩
    exact ⟨R.map (eval t), h0, Polynomial.natDegree_map_le.trans h1,
      fun m => by rw [Polynomial.coeff_map]; exact v049065 t Q _ (h2 m).1 (h2 m).2, by rw [Polynomial.eval_map, h3]⟩
  · rintro ⟨G, h0, h1, h2, h3⟩
    choose p hp he using fun m => v850030 t Q _ (h2 m)
    let R : Polynomial (MvPolynomial κ ℂ) := ∑ m ∈ Finset.range (Q + 1), Polynomial.monomial m (map w340002.subtype (p m))
    have hc : ∀ m, R.coeff m = if m ∈ Finset.range (Q + 1) then map w340002.subtype (p m) else 0 := fun m => by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    have hR : R.map (eval t) = G := Polynomial.ext fun m => by
      rw [Polynomial.coeff_map, hc]
      split_ifs with h
      · rw [eval_map]; exact he m
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]
    refine ⟨R, hR ▸ h0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hc, if_neg (by simp; omega)],
      fun m => ?_, by rw [← Polynomial.eval_map, hR, h3]⟩
    rw [hc]
    split_ifs
    · exact ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hp m), fun μ => by rw [coeff_map]; exact (_ : w340002).2⟩
    · exact ⟨by simp, fun μ => by simp⟩

theorem v791119 {W : w599178} {Q : ℕ} {f : ℂ} (h : w527098 W Q f) : ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ∧ s.card ≤ Q ∧ 1 ∈ s ∧
    v657442 (l * f) * Submodule.span w340002 (s : Set ℂ) ≤ W * Submodule.span w340002 (s : Set ℂ) := by
  classical
  obtain ⟨G, h0, h1, h2, h3⟩ := h
  have hn : 0 < G.natDegree := Polynomial.natDegree_pos_of_eval₂_root h0 (RingHom.id ℂ) h3 fun _ h => h
  have hm : ∀ j < G.natDegree, f ^ j ∈ Submodule.span w340002 (((Finset.range G.natDegree).image (f ^ ·) : Finset ℂ) : Set ℂ) :=
    fun j hj => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
  refine ⟨G.leadingCoeff, (Finset.range G.natDegree).image (f ^ ·), Polynomial.leadingCoeff_ne_zero.2 h0, h2 _,
    Finset.card_image_le.trans (by simpa using h1), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, pow_zero f⟩, ?_⟩
  rw [v657442, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, rfl, u, hu, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  have hj' := Finset.mem_range.1 hj
  show G.leadingCoeff * f * f ^ j ∈ _
  rw [mul_assoc, ← pow_succ']
  by_cases h : j + 1 < G.natDegree
  · exact Submodule.mul_mem_mul (h2 _) (hm _ h)
  · rw [show j + 1 = G.natDegree by omega]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h3
    rw [Polynomial.leadingCoeff, eq_neg_of_add_eq_zero_right h3]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm' => Submodule.mul_mem_mul (h2 _) (hm _ (Finset.mem_range.1 hm')))

theorem v896483 {W : w599178} {Q : ℕ} {ι : Type} (x : ι → ℂ) (h : ∀ i, w527098 W Q (x i)) (T : Finset ι) :
    ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ^ T.card ∧ s.card ≤ Q ^ T.card ∧ 1 ∈ s ∧ ∀ i ∈ T,
    v657442 (l * x i) * Submodule.span w340002 (s : Set ℂ) ≤ W ^ T.card * Submodule.span w340002 (s : Set ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, {1}, one_ne_zero, by simpa using Submodule.one_le.1 (le_refl (1 : w599178)), by simp, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨l, s, a0, a1, a2, a3, w560602⟩ := ih
    obtain ⟨l', s', w277002, w747348, w583709, w462446, w810668⟩ := v791119 (h i)
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    refine ⟨l * l', s * s', mul_ne_zero a0 w277002, Submodule.mul_mem_mul a1 w747348, Finset.card_mul_le.trans (Nat.mul_le_mul a2 w583709),
      by simpa using Finset.mul_mem_mul a3 w462446, fun j hj => ?_⟩
    rw [Finset.coe_mul, ← Submodule.span_mul_span, mul_mul_mul_comm (W ^ _)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_assoc l, w985628, mul_mul_mul_comm]
      exact mul_le_mul' (mul_le_mul' (w225901.2 a1) le_rfl) w810668
    · rw [mul_right_comm l, w985628, mul_mul_mul_comm]
      exact mul_le_mul' (w560602 j hj) (mul_le_mul' (w225901.2 w747348) le_rfl)

theorem v480059 {A W U : w599178} (h : A * U ≤ W * U) (n : ℕ) : A ^ n * U ≤ W ^ n * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * U = A * (A ^ n * U) := by ring
      _ ≤ A * (W ^ n * U) := mul_le_mul' le_rfl ih
      _ = W ^ n * (A * U) := by ring
      _ ≤ W ^ n * (W * U) := mul_le_mul' le_rfl h
      _ = _ := by ring

theorem v989340 (W : w599178) (s : Finset ℂ) (z : ℂ) (h : z ∈ W * Submodule.span w340002 (s : Set ℂ)) :
    ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u := by
  refine Submodule.mul_induction_on (C := fun z => ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u) h ?_ ?_
  · intro m hm n hn
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.1 hn
    exact ⟨fun u => g u • m, fun u => W.smul_mem _ hm, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun u => W.add_mem (hc u) (hc' u), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem fin {W : w599178} (h1 : 1 ∈ W) (l f : ℂ) (s : Finset ℂ) (w702372 : l ≠ 0) (s1 : 1 ∈ s)
    (ha : v657442 l * Submodule.span w340002 (s : Set ℂ) ≤ W * Submodule.span w340002 (s : Set ℂ))
    (hb : v657442 (l * f) * Submodule.span w340002 (s : Set ℂ) ≤ W * Submodule.span w340002 (s : Set ℂ)) :
    w527098 (W ^ (s.card * s.card)) s.card f := by
  classical
  have hm : ∀ m : Fin (s.card + 1), l ^ s.card * f ^ (m : ℕ) ∈ W ^ s.card * Submodule.span w340002 (s : Set ℂ) := fun m => by
    refine v480059 (A := v657442 l ⊔ v657442 (l * f)) (by rw [Submodule.sup_mul]; exact sup_le ha hb) _ ?_
    rw [← mul_one (l ^ _ * _)]
    refine Submodule.mul_mem_mul ?_ (Submodule.subset_span s1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 m.2)
    generalize (m : ℕ) = j at hd
    rw [hd, pow_add, pow_add, mul_right_comm, ← mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (w225901.1 le_sup_right) _) (Submodule.pow_mem_pow _ (w225901.1 le_sup_left) _)
  choose c hc he using fun m => v989340 _ _ _ (hm m)
  let a : s → Fin (s.card + 1) → ℂ := fun u m => c m u
  obtain ⟨r, I, hr, hk⟩ := w249835.w627130 a
  have hr' : r ≤ s.card := hr.trans ((finrank_range_le_card a).trans (by simp))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of a).mulVecLin) (by simp))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := w249835.v918387 (hk x fun u => congrFun hx u) hj
  have w951490 : ∀ m, v m ∈ W ^ (s.card * s.card) := fun m => by
    rcases v2 m with e | ⟨J, q, e⟩ <;> rw [e]
    · exact zero_mem _
    · have : w249835.w544947 a I J ∈ W ^ (s.card * s.card) := by
        rw [w249835.w544947, det_apply]
        refine Submodule.sum_mem _ fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (w857491 h1 ?_ (v459462 W _ _ (fun _ => s.card) fun i _ => hc _ _)) _
        simpa using Nat.mul_le_mul_right _ hr'
      rcases neg_one_pow_eq_or ℂ q with h | h <;> simpa [h] using this
  have co : ∀ m : Fin (s.card + 1), (Polynomial.ofFn (s.card + 1) v).coeff m = v m := fun m =>
    Polynomial.ofFn_coeff_eq_val_of_lt v m.2
  refine ⟨Polynomial.ofFn (s.card + 1) v, fun h => v0 (by rw [← co, h]; rfl),
    Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (by omega) v), fun m => ?_, ?_⟩
  · by_cases h : m < s.card + 1
    · exact (co ⟨m, h⟩).symm ▸ w951490 _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (not_lt.1 h)]; exact zero_mem _
  · rw [Polynomial.eval_eq_sum_range' (Polynomial.ofFn_natDegree_lt (by omega) v), Finset.sum_range]
    refine mul_left_cancel₀ (pow_ne_zero s.card w702372) ?_
    simp only [co, Finset.mul_sum, mul_left_comm (l ^ _), he, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := congrArg (· * u) (v1 ⟨u, hu⟩)
    simp only [dotProduct, Finset.sum_mul, zero_mul, a] at this
    exact Eq.trans (Finset.sum_congr rfl fun m _ => by ring) this

theorem w284787 : w471454 := by
  classical
  refine fun e => ⟨3 * e + 4, fun κ t x Q f hx hf => ?_⟩
  obtain ⟨l, s, a0, a1, a2, a3, w560602⟩ := v896483 x (fun i => (w041353 t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', w277002, w747348, w583709, w462446, w810668⟩ := v791119 ((w041353 x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 w560602
  have h1 : v657442 l * V x * Submodule.span w340002 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span w340002 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, v657442, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine w225901.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (w225901.2 (by simpa using a1)) le_rfl
    · exact w560602 i (Finset.mem_univ _)
  have h2 : ∀ z, v657442 z * Submodule.span w340002 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span w340002 (s' : Set ℂ) →
      v657442 (l ^ Q * z) * Submodule.span w340002 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span w340002 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, w985628, w183530, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (v657442 l ^ Q), ← mul_pow]
    exact mul_le_mul' (v480059 h1 Q) le_rfl
  have w802905 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (v841465 t) (Q * (e * Q))
  obtain ⟨G, w586492, g1, g2, w731638⟩ := fin w802905 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) w277002)
    (by simpa using Finset.mul_mem_mul a3 w462446) (h2 _ (mul_le_mul' (w225901.2 w747348) le_rfl)) (by rw [mul_assoc]; exact h2 _ w810668)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have w570428 : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (w041353 t _ f).2 ⟨G, w586492, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, w731638⟩
  have w969539 := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at w969539
  refine w857491 (v841465 t) ?_ w969539
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring

end w581521.W.w650980
