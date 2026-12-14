module

public import P.M54080

@[expose] public section

namespace w387988

open w351061 Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma w650807
    (w484628 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := w484628 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma w172675
    (w484628 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := w484628 (x + y) z
  have w042049 := w484628 (x + z) y
  have w182631 := w484628 x (y - z)
  have w682313 := w484628 y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at w042049
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at w182631
  linarith

private lemma w385194
    (w484628 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := w172675 w484628 x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma w423770
    (w484628 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := w650807 w484628
  have w962639 := w484628 (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at w962639
  have e1 := w385194 w484628 v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := w385194 w484628 v P (P i)
    rw [add_comm (P i)]
    linarith
  have w540136 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have w117673 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [w117673]
  linarith

end Pairing

private lemma w795581 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma w280087 {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (w573381 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have w579418 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine w573381 (funext fun i => ?_)
  rcases mul_eq_zero.mp (w579418 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma w871663 : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem w634751 : w670670 := by
  intro d s w121828 w484628 w389187 w760975 k
  obtain ⟨hc, hl⟩ := w389187
  set c : ℝ := 1 / (d : ℝ) with w839225
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [w839225, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [w839225]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ w159613 P hP
  obtain ⟨A₀, B₀, e, hdisc, w418967, -, w244452⟩ := w121828 W hΔ w159613
  have w476469 : ∀ x y,
      w663271 (W.baseChange ℚ) (x + y) + w663271 (W.baseChange ℚ) (x - y) =
      2 * w663271 (W.baseChange ℚ) x + 2 * w663271 (W.baseChange ℚ) y := by
    intro x y
    simp only [w244452, map_add, map_sub]
    exact w484628 A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ w444119 A₀ B₀ := by
    unfold w444119
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * w444119 A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have w382418 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * w444119 A₀ B₀ ≤ w663271 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v w573381
    rw [w244452]
    refine hl A₀ B₀ hdisc w418967 _ fun ht => w280087 hP w573381 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let w139207 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (w663271 (W.baseChange ℚ) (P i + P j) - w663271 (W.baseChange ℚ) (P i) -
      w663271 (W.baseChange ℚ) (P j)) / 2
  have w365541 : ∀ v : Fin k → ℤ, ∑ i, ∑ j, w139207 i j * (v i : ℝ) * (v j : ℝ) =
      w663271 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [w423770 w476469 v P]
    rfl
  have hsymm : w139207.IsSymm := by
    ext i j
    simp only [w139207, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := w760975 k w139207 (c * w444119 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v w573381 => (w382418 v w573381).trans_eq (w365541 v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have w908846 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * w444119 A₀ B₀ ≤ w663271 (W.baseChange ℚ) (Q l) :=
    fun l => w382418 _ (w908846 l)
  have w728137 : ∀ l, w663271 (W.baseChange ℚ) (Q l) * (c * w444119 A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * w139207.det := by
    intro l
    refine (w795581 (fun m => w663271 (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (w365541 _).symm).trans_le hU
  have w266882 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [w266882 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : v292456 (W.baseChange ℚ) P = w139207.det := rfl
    have w767044 : 0 ≤ w663271 (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have w424931 : w663271 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * w139207.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) w767044).trans (w728137 l)
    have w557112 : 0 ≤ w139207.det := by
      have w954857 : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg w767044 (pow_pos hμ₀ (k - 1)).le).trans w424931
      exact nonneg_of_mul_nonneg_right (by linarith) w954857
    have w462571 : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have w313712 : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact w871663
    rw [hreg]
    simp only [w064432]
    push_cast
    calc w663271 (W.baseChange ℚ) (Q l)
        ≤ w663271 (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right w767044 w313712
      _ = w663271 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * w139207.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right w424931 (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * w139207.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * w139207.det := by ring

end w387988
