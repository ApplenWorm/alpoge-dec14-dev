import P.M99855
import P.M25899

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open w581521 w581521.w380013 w581521.w380013.H Polynomial Finset

def w038366 (k : ℕ) : ℕ := (2 * w607228.K k + 1) ^ k * (w607228.K k * w607228.K k)
def w879939 (k : ℕ) : ℕ := (3 * (k * k * (k * (w038366 k + w038366 k))) + 1 + 1) * w038366 k * k
def w908345 (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + w879939 (n + 1))
theorem w986759 (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → v568754 S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ w038366 k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := w607228.w636971 k
  rw [w038366]
  generalize w607228.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (w691908 Subtype.val)
  have w575652 : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ w691908 Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((w575652 v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a w845128 b w841755 m c => ?_, fun σ a b => ?_, fun a w845128 b w841755 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a w845128, hu v b w841755, hu v _ m, ((w575652 v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [w575652, w575652, g.surjective.forall, w691908, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((w575652 v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, w845128⟩ ⟨b, w841755⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a w845128, h0 b w841755, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((w575652 v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ w845128, hu _ _ w841755] at this
    exact h3 this
theorem v537254 (fx : w409063) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → v568754 S → 0 ∈ S → (∀ b ∈ S, w125441 b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ w879939 k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ w125441 (W * F b) ∧ w125441 (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := w986759 k
  rw [w879939]
  generalize w038366 k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, w694113, w033666⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (w846278 (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have w828684 : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := w033666 _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (w081324 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact w081324 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have w333723 : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine w828684 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have w991243 : ∀ c ∈ S, u c ∈ w732818 := fun c m => by
    have := (hS c m).1.mul (w465862 s)
    change w125441 _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => w014391 (w991243 c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have w042049 : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ w732818 := fun d => prod_mem fun c m => pow_mem (w991243 c m) _
  obtain ⟨W, w492572, hW, w990987⟩ := w313825 fx (fun σ => st.v227210 σ fun b _ => by rw [map_pow, us]) (w624749 (w042049 fun _ => E)) (w014391 (w042049 _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → w125441 (W * ∏ c ∈ S, u c ^ d c) := fun d h => w990987 _ (by
    convert w624749 (w042049 fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have w042989 : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, w492572, ?_, fun σ b => st.v227210 σ fun c _ => by rw [map_zpow₀, us, w694113],
    fun b => ⟨w042989 b, it _ (e1 b), ?_⟩, fun a w845128 b w841755 m => ?_, fun m m0 a w845128 b w841755 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (w962675 _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c w871141 => by rw [e2 a w845128 b w841755 m, zpow_add₀ (u0 c w871141)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨w845128, w841755, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine w065232 fx (w042049 _) (w042049 _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (w042989 b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c w871141 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c w871141), ← zpow_add₀ (u0 c w871141)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix w063846 w581521.L
theorem v384309 (w109143 : w851932.w851079) (D : w063846) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : w295602 D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ w908345 D.n C, w380013.w385834 D t θ N := by
  classical
  have hc := v537254 v817048 (D.n + 1)
  rw [w908345]
  generalize w879939 (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (w684624 t) = w692049.w277309 (ad D.L ℤ t) := by
    ext; simp only [ad, w692049.w277309, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [w684624]
  have w445233 : w770129 ℝ (ad D.L ℚ (w684624 t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show w770129 ℝ (ad D.L ℚ (w684624 t)) = ad D.L ℝ (w729349 (w684624 t)) from w092314 ℝ _, w605519, e, neg_zero, zero_smul]
  have h := (w084669 (w048642 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : v568754 (insert 0 (w025910 (ad D.L ℚ (w684624 t)))) := fun σ b => by rw [mem_insert, mem_insert, w420860 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (w973350 (A := ad D.L ℚ (w684624 t))))
  have z := mem_insert_self 0 (w025910 (ad D.L ℚ (w684624 t)))
  have hS : ∀ b ∈ insert 0 (w025910 (ad D.L ℚ (w684624 t))), w125441 b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := w583687 m
    refine ⟨w729108 (eT ▸ w454419 _) ev v0, w605760 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, w092314]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [w684624, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (w025910 (ad D.L ℚ (w684624 t))) = S at h st cd z hS
  obtain ⟨F, W, w492572, w104045, w459039, w367924, w931733, w421781⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den v817048 st (R := C * B) cd one_pos (fun i j => by simpa [eT, w692049.w277309] using w616540 _) (by simpa using hS)
  have w042989 : F 0 = 1 := mul_left_cancel₀ (w367924 0).1 (by rw [← w931733 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := w034678 v817048 st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => w459039 σ b
  obtain ⟨Q, hQ⟩ := w034678 v817048 st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, w459039]
  simp only [id] at hP hQ
  have w674330 : aeval (ad D.L ℚ (w684624 t)) Q * aeval (ad D.L ℚ (w684624 t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (w367924 b).1]).trans (map_one _))
  have w399631 := mul_eq_one_comm.1 w674330
  have hm := w033987 h fun a w845128 b w841755 m => by rw [hP a w845128, hP b w841755, hP _ m, w931733 a w845128 b w841755 m]
  have w971534 : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → w343542 (aeval (ad D.L ℚ (w684624 t)) P) *ᵥ y = y := fun P h =>
    (w087108 w445233 P).trans (by rw [w807418 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have w396367 : ∀ P : ℚ[X], (∀ b ∈ S, w125441 (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (w684624 t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (w684624 t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, w087108 e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 w492572, (w109143 D y hy _ hm (det_ne_zero_of_left_inverse w674330) (w971534 P ((hP 0 z).trans w042989))).1.2.2, _,
    (w109143 D y hy _ (hm.v308409 w399631) (det_ne_zero_of_left_inverse w399631) (w971534 Q (by rw [hQ 0 z, w042989, inv_one]))).1.2.2, w674330, w399631, fun i j =>
    ⟨w396367 P (fun b m => hP b m ▸ (w367924 b).2.1) i j, w396367 Q (fun b m => hQ b m ▸ (w367924 b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl w104045).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (w962675 _ B))
  obtain ⟨G, hG⟩ := w034678 v817048 st (F := id) (w421781 m m0) (fun σ b _ => by rw [map_pow, w459039]) fun _ _ _ => rfl
  have w659517 : aeval (aeval (ad D.L ℚ (w684624 t)) P ^ m) G = ad D.L ℚ (w684624 t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b w841755 => by rw [← aeval_algHom_apply, map_pow, hP b w841755, aeval_X]; exact hG b w841755).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem w659517.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← w659517, w047870 (e.trans (one_smul ℚ a).symm), w807418 (r := 0) (by simpa [w042989] using hG 0 z), zero_smul]
  · rw [← map_pow, w047870 (e.trans (zero_smul ℚ a).symm), w807418 (r := 1) (by simp [hP 0 z, w042989]), one_smul]

end w399838.w814828
