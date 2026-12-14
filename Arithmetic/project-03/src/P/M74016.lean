import P.M44426
import P.M50812
import P.M55551
import P.M19804

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial NumberField

theorem w773307 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : w283715 A) (hC : w937905 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t w822690 w688233 : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (w041014 : Module.finrank ℚ K ≤ k.factorial) (hα : w792472 α)
    (w795580 : ∀ i, (P i).natDegree ≤ k) (w962674 : ∀ i, w091271 ((B : ℝ) + 1) (α i))
    (w982678 : ∀ i j, w091271 ((B : ℝ) + 1) ((P i).coeff j))
    (w817546 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ w822690)
    (w742565 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ w688233) (m : ℕ)
    (hm : (w822690 : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + w688233 * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have w823810 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have w463900 : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have w295084 : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have w912729 : ∀ i, α i ∈ F := fun i => by
    have := w295084 (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := w295084 (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((w795580 i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, w091271 ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact w962674 i
    | right q =>
      simp only [g, Fin.append_right]
      exact w982678 _ _
  let w443601 : Fin n → F := fun i => ⟨α i, w912729 i⟩
  let w682469 : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have w294666 : ∀ i, (w682469 i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (w795580 i))]
    simp [w682469, Polynomial.map_sum]
  have w921596 : ∀ i, (w682469 i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), w294666]
    exact w795580 i
  have heval : ∀ j, algebraMap F K ((w682469 j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← w294666 j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have w468871 : (w682469 i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have w057761 : w792472 w443601 := by
    refine ⟨fun j h0 => hα.1 j (by simpa [w443601] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [w443601] using this
  have w418463 : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans w041014
  have w950611 : ∀ {N : ℕ} (v : Fin N → F), v818239 (fun j => algebraMap F K (v j)) = v818239 v :=
    fun v => w926717 F K (algebraMap F K) _ v
  have w936355 : ∀ {N : ℕ} (v : Fin N → F), w819823 (fun j => algebraMap F K (v j)) = w819823 v := by
    intro N v
    unfold w819823
    rw [← w950611]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have w818112 : w819823 w443601 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← w936355]
    exact w275519 K n _ α hB1 w962674
  have w347302 : ∀ j, w819823 (fun l : Fin (k + 1) => (w682469 j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← w936355]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((w682469 j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, w294666]
    rw [hc]
    exact w275519 K (k + 1) _ _ hB1 fun l => w982678 j l
  have w878556 : w561748 k w443601 w682469 ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold w561748
    have hsum : ∑ j, w819823 (fun l : Fin (k + 1) => (w682469 j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => w347302 j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have w190087 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let w983202 : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, w295084 p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range w983202) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have w102701 : (F.val : F → K) '' Set.range w983202 = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [w102701]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl w983202 htop
  have w640089 : w819823 w983202 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← w936355]
    exact w275519 K _ _ g hB1 hgB
  have w579527 : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ w688233 := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast w742565 _ this _ w418463
  have w331450 : Real.log |(discr F : ℝ)| ≤ w688233 * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + w819823 w983202)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ w688233 * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right w579527 (by linarith)
  have w285666 : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + w561748 k w443601 w682469 + Real.log |(discr F : ℝ)|) ≤ m := by
    have w010422 : (A n k (Module.finrank ℚ F) t : ℝ) ≤ w822690 := by exact_mod_cast w817546 n hnk _ w418463
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + w688233 * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + w561748 k w443601 w682469 + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + w688233 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ w822690 * (1 + (k + 1) * ((B : ℝ) + 1) + w688233 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right w010422 hY
      _ ≤ m := hm
  have w793207 := hA n k (Module.finrank ℚ F) t h2 F rfl w443601 w682469 w057761 w921596 m w285666
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i w468871
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at w793207
  have hsum : ∑ j, algebraMap F K ((w682469 j).eval (m : F) * w443601 j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at w793207
  simp only [map_mul, map_pow] at w793207
  have w870330 : v818239 w443601 ≤ Real.log ((B : ℝ) + 1) :=
    ((w196871 F n w443601).2).trans w818112
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) w793207
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end w439130.v447140.v204334
