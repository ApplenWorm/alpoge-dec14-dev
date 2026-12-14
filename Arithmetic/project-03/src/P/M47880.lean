module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Height AdmissibleAbsValues

theorem w982923 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ |(n : ℝ)| := by
  have h : v (n : K) = v ((n.natAbs : ℕ) : K) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [h]
  calc v ((n.natAbs : ℕ) : K) ≤ (n.natAbs : ℝ) := v.apply_nat_le_self _
    _ = |(n : ℝ)| := by simp

theorem w834248 {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : (⋃ i : {i // x i ≠ 0},
      Function.mulSupport fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦ v.val (x i)).Finite :=
    Set.finite_iUnion fun i ↦ hasFiniteMulSupport i.2
  refine hfin.subset fun v w573381 ↦ ?_
  by_contra hnot
  have key : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi ↦ by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp w573381
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ (key i₀ hi₀).ge)
  rcases eq_or_ne (x i) 0 with h | h
  · rw [h, map_zero]
    exact zero_le_one
  · exact (key i h).le

theorem w233970 {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι] [Finite ι'] (u : ι → K) (a : ι' → K) (p q : ι' → ℤ) (f g : ι' → ι)
    (B : ℝ) (hB : 1 ≤ B) (hp : ∀ k, |(p k : ℝ)| ≤ B) (hq : ∀ k, |(q k : ℝ)| ≤ B)
    (ha : ∀ k, a k = (p k : K) * u (f k) + (q k : K) * u (g k)) :
    mulHeight a ≤ (2 * B) ^ totalWeight K * mulHeight u := by
  have H₀ : 1 ≤ (2 * B) ^ totalWeight K * mulHeight u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_mulHeight u)
  rcases eq_or_ne a 0 with h | h
  · simpa [h] using H₀
  rcases eq_or_ne u 0 with hu | hu
  · exfalso
    apply h
    funext k
    simp [ha k, hu]
  have : Nonempty ι' := (Function.ne_iff.mp h).nonempty
  have : Nonempty ι := (Function.ne_iff.mp hu).nonempty
  have w075085 (v : AbsoluteValue K ℝ) : ⨆ k, v (a k) ≤ 2 * B * ⨆ i, v (u i) := by
    refine ciSup_le fun k ↦ ?_
    have h1 : v (u (f k)) ≤ ⨆ i, v (u i) := Finite.le_ciSup_of_le (f k) le_rfl
    have h2 : v (u (g k)) ≤ ⨆ i, v (u i) := Finite.le_ciSup_of_le (g k) le_rfl
    have hp' : v (p k : K) ≤ B := (w982923 v _).trans (hp k)
    have hq' : v (q k : K) ≤ B := (w982923 v _).trans (hq k)
    rw [ha k]
    calc v ((p k : K) * u (f k) + (q k : K) * u (g k))
        ≤ v ((p k : K) * u (f k)) + v ((q k : K) * u (g k)) := v.add_le _ _
      _ = v (p k : K) * v (u (f k)) + v (q k : K) * v (u (g k)) := by rw [map_mul, map_mul]
      _ ≤ B * (⨆ i, v (u i)) + B * (⨆ i, v (u i)) :=
          add_le_add (mul_le_mul hp' h1 (v.nonneg _) (by linarith))
            (mul_le_mul hq' h2 (v.nonneg _) (by linarith))
      _ = 2 * B * (⨆ i, v (u i)) := by ring
  have hnon (v : (nonarchAbsVal : Set (AbsoluteValue K ℝ))) :
      ⨆ k, v.val (a k) ≤ ⨆ i, v.val (u i) := by
    have w573381 := isNonarchimedean _ v.prop
    refine ciSup_le fun k ↦ ?_
    have h1 : v.val (u (f k)) ≤ ⨆ i, v.val (u i) := Finite.le_ciSup_of_le (f k) le_rfl
    have h2 : v.val (u (g k)) ≤ ⨆ i, v.val (u i) := Finite.le_ciSup_of_le (g k) le_rfl
    have hp' : v.val (p k : K) ≤ 1 := w573381.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
      (map_neg_eq_map v.val)
    have hq' : v.val (q k : K) ≤ 1 := w573381.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
      (map_neg_eq_map v.val)
    have hS : 0 ≤ ⨆ i, v.val (u i) := Real.iSup_nonneg_of_nonnegHomClass v.val _
    rw [ha k]
    refine (w573381 _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc v.val (p k : K) * v.val (u (f k)) ≤ 1 * ⨆ i, v.val (u i) :=
            mul_le_mul hp' h1 (v.val.nonneg _) zero_le_one
        _ = ⨆ i, v.val (u i) := one_mul _
    · rw [map_mul]
      calc v.val (q k : K) * v.val (u (g k)) ≤ 1 * ⨆ i, v.val (u i) :=
            mul_le_mul hq' h2 (v.val.nonneg _) zero_le_one
        _ = ⨆ i, v.val (u i) := one_mul _
  have hw : (2 * B) ^ totalWeight K =
      ((archAbsVal : Multiset (AbsoluteValue K ℝ)).map fun _ ↦ 2 * B).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
  rw [mulHeight_eq h, mulHeight_eq hu, ← mul_assoc, hw, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by linarith) (Real.iSup_nonneg_of_nonnegHomClass v _))
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ w075085 v
  · exact finprod_le_finprod₀ (w834248 h)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (w834248 hu) hnon

theorem w786727 : w630229 := by
  intro F _ _ m α y x hy hyx
  obtain ⟨j₀, w095346⟩ := Function.ne_iff.mp hy
  have hc0 : (y j₀ : F) ≠ 0 := Int.cast_ne_zero.mpr w095346
  refine ⟨fun i ↦ α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀,
    x ∘ j₀.succAbove, ?_, ?_, ?_⟩
  · have hyx' : (y j₀ : F) * x j₀ + ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) = 0 := by
      have := congrArg (Int.cast : ℤ → F) hyx
      rw [dotProduct, Fin.sum_univ_succAbove _ j₀] at this
      push_cast at this
      exact this
    have hs : ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) = -((y j₀ : F) * x j₀) := by
      linear_combination hyx'
    rw [Fin.sum_univ_succAbove (fun i ↦ α i * (x i : F)) j₀]
    dsimp only [Function.comp_apply]
    have key : ∑ i, (α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀) *
          (x (j₀.succAbove i) : F) =
        ∑ i, α (j₀.succAbove i) * (x (j₀.succAbove i) : F) -
          α j₀ / (y j₀ : F) * ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [key, hs, mul_neg, ← mul_assoc, div_mul_cancel₀ _ hc0]
    ring
  · exact Real.iSup_le (fun i ↦ Finite.le_ciSup_of_le (j₀.succAbove i) le_rfl)
      (Real.iSup_nonneg fun i ↦ abs_nonneg _)
  · set α' : Fin m → F := fun i ↦ α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀
      with hα'
    have w310462 : ∀ j, |(y j : ℝ)| ≤ w646365 y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
    have hB : 1 ≤ w646365 y := by
      have : (1 : ℝ) ≤ |(y j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs w095346
      exact this.trans (w310462 j₀)
    set u : Fin (m + 2) → F := Fin.cons 1 α with hu
    set w : Fin (m + 1) → F := (y j₀ : F) • (Fin.cons 1 α' : Fin (m + 1) → F) with hw
    have hle : mulHeight w ≤ (2 * w646365 y) ^ totalWeight F * mulHeight u := by
      refine w233970 u w (fun _ ↦ y j₀) (Fin.cons 0 fun i ↦ -y (j₀.succAbove i))
        (Fin.cons 0 fun i ↦ (j₀.succAbove i).succ) (fun _ ↦ j₀.succ) (w646365 y) hB
        (fun _ ↦ w310462 j₀) (fun k ↦ ?_) (fun k ↦ ?_)
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simpa using zero_le_one.trans hB
        · simpa using w310462 _
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simp [hw, hu]
        · simp only [hw, hu, hα', Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Int.cast_neg]
          field_simp
          ring
    have hmw : mulHeight w = mulHeight (Fin.cons 1 α' : Fin (m + 1) → F) :=
      mulHeight_smul_eq_mulHeight _ hc0
    have hne1 : (Fin.cons 1 α' : Fin (m + 1) → F) ≠ 0 := fun h ↦ by
      simpa using congrFun h 0
    have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
    have e1 : w126728 (Fin.cons 1 α' : Fin (m + 1) → F) = mulHeight (Fin.cons 1 α' : Fin (m + 1) → F) := by
      rw [NumberField.mulHeight_eq hne1]
      rfl
    have e2 : w126728 u = mulHeight u := by
      rw [NumberField.mulHeight_eq hne2]
      rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
    have w895881 : (totalWeight F : ℝ) = Module.finrank ℚ F := by
      exact_mod_cast totalWeight_eq_finrank F
    have h2B : (0 : ℝ) < 2 * w646365 y := by linarith
    have w463900 : Real.log (mulHeight (Fin.cons 1 α' : Fin (m + 1) → F)) ≤
        (Module.finrank ℚ F : ℝ) * Real.log (2 * w646365 y) + Real.log (mulHeight u) := by
      rw [← hmw, ← w895881, ← Real.log_pow, ← Real.log_mul (pow_pos h2B _).ne' (mulHeight_pos u).ne']
      exact Real.log_le_log (mulHeight_pos w) hle
    show Real.log (w126728 (Fin.cons 1 α' : Fin (m + 1) → F)) / (Module.finrank ℚ F : ℝ) ≤
      Real.log (w126728 u) / (Module.finrank ℚ F : ℝ) + Real.log (2 * w646365 y)
    rw [e1, e2, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end w439130.v447140.v804606
