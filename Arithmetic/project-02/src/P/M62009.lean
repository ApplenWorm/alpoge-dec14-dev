import P.M28213

noncomputable section

open Set Polynomial

namespace w439130.w705092.w494574.w561867

variable {k d n : ℕ}

private lemma w106965 {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    v730958 (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [v730958, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma w446579 (b : Fin d → ℂ) : (v730958 b).Monic ∧ (v730958 b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [v730958, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma w573687 (u : w490443 k d n) :
    v730958 (w802733 (d + n) u) = v730958 u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := w446579 u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine w106965 (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def w084113 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma w084113.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    w084113 (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma w084113.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : w084113 (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma w084113.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : w084113 f) (hg : w084113 g) : w084113 (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma w084113.v121055 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : w084113 f) (hg : w084113 g) : w084113 (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma w084113.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : w084113 f) (hg : w084113 g) : w084113 (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma w084113.v078602 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, w084113 (f i)) : w084113 (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma w084113.v227210 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, w084113 (f i)) : w084113 (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w084113.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma w137328 (D : ℕ) : AnalyticOnNhd ℂ (w802733 D : w490443 k d n → Fin D → ℂ) univ := by
  have hm : w084113 (fun u : w490443 k d n => v730958 u.1.2) := by
    unfold v730958
    refine (w084113.const _).add (w084113.v078602 _ fun i _ => ?_)
    refine (w084113.C ?_).mul (w084113.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : w084113 (fun u : w490443 k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine w084113.v227210 _ fun i _ => (w084113.const _).v121055 (w084113.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma w831490 (w972456 : w823593.w734492) (hk : 0 < k) (u : w490443 k d n)
    (hu : u.w767388) : (v730958 u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have w751357 := (w972456 k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, w062960⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and w751357).exists
  have w098827 : (v730958 u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have w432456 : ¬(v730958 u.1.2).IsRoot (u.2 i).1 := fun h =>
    (w446579 u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 w098827 h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma w160360 {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : v730958 b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    v730958 (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [v730958, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have w745081 : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have w295639 : v730958 (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (v730958 b).comp q := by
      rw [v730958, v730958, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (v730958 b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [w295639, w745081, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem w707585 : w731951 := by
  intro w265778 k d n D hk hD
  subst hD
  refine ⟨w137328 _, fun u => ⟨w573687 u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [w573687]
    exact w831490 w265778.w972456 hk u hu
  · rw [w573687] at hy ⊢
    have := w160360 rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [w490443.v563462, w209440.v563462, pow_mul] using this

end w439130.w705092.w494574.w561867
