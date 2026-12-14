import P.M54823

noncomputable section
namespace w439130.w893729.w052580
namespace w680604
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem w240660 {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    w581994 (A * B) s = fun i => ∑ k, A i k • w581994 B s k := by
  funext i
  simp only [w581994, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem w768707 {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem w994869 {n : ℕ} (w858269 : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • w581994 w858269 s k = m) :
    w581994 (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * w858269) s = Function.update (w581994 w858269 s) i0 m := by
  rw [w240660]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem w688934 (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (w858269 : Matrix (Fin n) (Fin n) E)
    (h0 : w767388 (FinitePlace.mk P) M0 s w858269) :
    ∃ B, w767388 (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P w858269.det * Ideal.absNorm P.asIdeal := by
  have w217731 := w202403 P M0 m hm hP
  obtain ⟨π, w635700, w026012⟩ := w174183 P
  set v := FinitePlace.mk P with w826706
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at w026012; exact (inv_pos.mpr hN).ne' w026012.symm
  have h2 : p • m ∈ Submodule.span (v142819 v) (Set.range (w581994 w858269 s)) := by
    rw [h0.2, ← w313192]; exact Submodule.subset_span (hP π w635700)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with w136706
  have hc' : ∑ i, c' i • w581994 w858269 s i = p • m := by
    rw [← hc]; simp only [w136706, w239143]
  have w144612 : ∀ i, v (c' i) ≤ 1 := fun i => (w020843.v903242 v _).mp (c i).2
  have w254000 : ∑ i, (c' i / p) • w581994 w858269 s i = m := by
    have e : ∀ i, (c' i / p) • w581994 w858269 s i = p⁻¹ • (c' i • w581994 w858269 s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, w802658⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply w217731
    rw [← h0.2, ← w254000]
    refine Submodule.sum_mem _ fun i _ => w738408 ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [w020843.v903242, map_div₀, w026012, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (w144612 i) (fun h => hno ⟨i, h⟩)
    have := w081328 P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at w802658; exact zero_ne_one w802658
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * w858269, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, w768707]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [w994869 w858269 s i0 _ m w254000]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (w581994 w858269 s) i0 m i = w581994 w858269 s i := by simp [hi]
        rw [hri]
        have : w581994 w858269 s i ∈ Submodule.span (v142819 v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (v142819 v) (Set.range (Function.update (w581994 w858269 s) i0 m)) with hS
      have w351207 : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have w222182 : ∀ i, i ≠ i0 → w581994 w858269 s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • w581994 w858269 s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • w581994 w858269 s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • w581994 w858269 s k) (Finset.mem_univ i0)
      have e : w581994 w858269 s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • w581994 w858269 s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : w581994 w858269 s i0 ∈ S := by
        rw [e]
        refine w738408 (w086494 w802658) (sub_mem (w738408 (w091256 v π) w351207)
          (Submodule.sum_mem _ fun k hk => w738408 (c k).2 (w222182 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, w581994 w858269 s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact w222182 i hi
      have w646646 : Submodule.span (v142819 v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (w646646 (Submodule.subset_span hy)) ?_
      rw [w313192]; exact w738408 (w091256 v r) w351207
  · rw [Matrix.det_mul, w768707]
    simp only [map_mul, map_div₀, w802658, w026012, one_div, inv_inv]
    ring

end w680604
end w439130.w893729.w052580
