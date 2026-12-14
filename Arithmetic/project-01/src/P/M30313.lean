import P.M62711
set_option autoImplicit false

noncomputable section
namespace w249175.P
open Matrix

lemma w799124.w747341 {T : Type} [AddCommGroup T] (q : T → ℝ) (h : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    ∃ β : T →+ T →+ ℝ, (∀ a b, β a b = (q (a + b) - q a - q b) / 2) ∧ ∀ a, β a a = q a := by
  have h0 : q 0 = 0 := by
    have h1 := h 0 0
    rw [add_zero, sub_zero] at h1
    linarith
  have h3 : ∀ x y z, q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := fun x y z => by
    have h1 := h (x + z) y
    have h2 := h (y + z) x
    have h4 := h z (x - y)
    have h5 := h x y
    rw [show x + z + y = x + y + z by abel] at h1
    rw [show y + z + x = x + y + z by abel] at h2
    rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h4
    linarith
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (q (x + y) - q x - q y) / 2) fun y z => ?_)
    fun x y => AddMonoidHom.ext fun z => ?_, fun _ _ => rfl, fun a => ?_⟩
  · rw [← add_assoc, h3]
    ring
  · show (q (x + y + z) - q (x + y) - q z) / 2 = (q (x + z) - q x - q z) / 2 + (q (y + z) - q y - q z) / 2
    rw [h3]
    ring
  · show (q (a + a) - q a - q a) / 2 = q a
    have h1 := h a a
    rw [sub_self, h0] at h1
    linarith

lemma w799124.v489398 {T : Type} [AddCommGroup T] (q : T → ℝ) (h : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) {r : ℕ}
    (P : Fin r → T) (n : Fin r → ℤ) : ((fun i => (n i : ℝ)) ⬝ᵥ (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) *ᵥ
      fun i => (n i : ℝ)) = q (∑ i, n i • P i) := by
  obtain ⟨β, h1, h2⟩ := w799124.w747341 q h
  rw [← h2, map_sum β, AddMonoidHom.finsetSum_apply]
  simp only [← h1, dotProduct, mulVec, of_apply, map_sum, map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma w799124.v456095 {T : Type} [AddCommGroup T] {r : ℕ} (P : Fin r → T) (hP : LinearIndependent ℤ P) (n : Fin r → ℤ)
    (hn : n ≠ 0) : ¬ IsOfFinAddOrder (∑ i, n i • P i) := fun h => by
  obtain ⟨k, hk, h1⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 h
  refine hn (funext fun i => ?_)
  have h2 := Fintype.linearIndependent_iff.1 hP (fun i => k * n i) (by simpa only [Finset.smul_sum, smul_smul] using h1) i
  exact (mul_eq_zero.1 h2).resolve_left hk

lemma w799124.fin {T : Type} [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T) (d : ℝ) (hB : 0 < B)
    (h1 : ∀ n : Fin r → ℤ, n ≠ 0 → 1 ≤ B * q (∑ i, n i • P i)) (n : Matrix (Fin r) (Fin r) ℤ) (hn : n.det ≠ 0)
    (h2 : ∏ j, q (∑ i, n j i • P i) ≤ r ^ r * d) : 1 ≤ (B * r) ^ r * d ∧
      ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * d ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t} := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h3 : ∀ j, 1 ≤ B * q (∑ i, n j i • P i) := fun j => h1 _ fun h => hn (det_eq_zero_of_row_eq_zero j (congrFun h))
  have h4 : ∏ j, B * q (∑ i, n j i • P i) ≤ (B * r) ^ r * d := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : ∀ s : Finset (Fin r), 1 ≤ ∏ j ∈ s, B * q (∑ i, n j i • P i) := fun s =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => h3 j
  refine ⟨(h5 _).trans h4, (B * r) ^ r * d / B, n.det.natAbs, Int.natAbs_ne_zero.2 hn,
    (mul_div_cancel₀ _ hB'.ne').le, fun i => ?_⟩
  have w911673 : n.det • P i = ∑ j, n.adjugate i j • ∑ l, n j l • P l := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← mul_apply, adjugate_mul, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h7 : n.det • P i ∈ AddSubgroup.closure {a | q a ≤ (B * r) ^ r * d / B} := by
    rw [w911673]
    refine sum_mem fun j _ => zsmul_mem (AddSubgroup.subset_closure ?_) _
    refine (le_div_iff₀' hB').2 (le_trans ?_ h4)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (h3 j)) (h5 _)
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
  exact zsmul_mem h7 _

end w249175.P

theorem w249175.P.v675756 (hM : w249175.w883798) : w249175.w672629 := by
  intro T _ q B r P hq hB h1 hP
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h2 := fun n hn => h1 _ (w249175.P.w799124.v456095 P hP n hn)
  obtain ⟨n, hn, h3⟩ := hM r (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) (1 / B) (by positivity)
    (Matrix.IsSymm.ext fun i j => by
      simp only [Matrix.of_apply]
      rw [add_comm]
      ring)
    fun n hn => by
      rw [w249175.P.w799124.v489398 q hq.2]
      exact (div_le_iff₀' hB').2 (h2 n hn)
  simp only [w249175.P.w799124.v489398 q hq.2] at h3
  exact w249175.P.w799124.fin q B r P _ hB h2 n hn h3
