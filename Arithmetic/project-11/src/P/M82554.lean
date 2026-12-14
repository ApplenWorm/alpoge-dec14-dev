import P.M96138
import P.M65151

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem w965765 {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    w126728 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem w249055 {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, w577833 B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (w786090 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : v818239 ξ ≤ Real.log (w715702 B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have w119855 := w494918 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have w477261 : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact w477261
  have w441061 : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 w441061 ⟨ξ, hmem ξ w786090⟩
  have w577141 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using w577141)
  have w579870 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w188267 : ∀ w : InfinitePlace F, w467041 w r ≤ w715702 B := fun w =>
    ciSup_le fun j => (w651578 w _).trans (w112977 B f i j)
  have w788350 : ∀ w : InfinitePlace F, 0 ≤ w467041 w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have w327233 : ∀ v : FinitePlace F, w369295 v r ≤ 1 := fun v =>
    ciSup_le fun j => w109083 v (B f i j)
  have w844886 : ∀ v : FinitePlace F, 0 ≤ w369295 v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, w467041 w r ^ w.mult ≤ w715702 B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, w467041 w r ^ w.mult ≤ ∏ w : InfinitePlace F, w715702 B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w788350 w) _)
            (fun w _ => pow_le_pow_left₀ (w788350 w) (w188267 w) _)
      _ = w715702 B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : w126728 r ≤ w715702 B ^ Module.finrank ℚ F := by
    unfold w126728
    calc (∏ w : InfinitePlace F, w467041 w r ^ w.mult) * ∏ᶠ v : FinitePlace F, w369295 v r
        ≤ w715702 B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (w467318 w844886 w327233)
            (finprod_nonneg fun v => w844886 v) (pow_nonneg (by linarith) _)
      _ = w715702 B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < w126728 r := by
    rw [w965765 r hr0]
    exact Height.mulHeight_pos r
  rw [w577141]
  unfold v818239
  rw [w965765 _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← w965765 r hr0, div_le_iff₀ w579870]
  calc Real.log (w126728 r) ≤ Real.log (w715702 B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (w715702 B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem w782857 {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (w573381 : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) w573381
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) w573381
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem w196700 {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem w510543 : w329530 := by
  classical
  intro w939421 hR N q d t u hN K _ _ hd B hB T w254510 w461042 y hy c a J hc1 hw w573381 hvol w513829 w251034 ξ hξ w786090
  replace w251034 := PLift.up w251034
  have w110546 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have w016579 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w222414 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w119855 := w494918 B
  have hℓ : 0 ≤ Real.log (w715702 B) := Real.log_nonneg w119855
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w767044 : 1 + Real.log (w715702 B) ≤ w758976 B := by unfold w758976; linarith
  have w285666 : ((w939421 N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * w758976
      B ≤ J := by
    have h := w513829
    simp only [w761581] at h
    push_cast at h
    linarith
  have w232243 : (0 : ℝ) ≤ w939421 N q d t u := Nat.cast_nonneg _
  have w133326 : 0 ≤ w758976 B := by linarith
  have w149917 : ((u : ℝ) + 1) * w758976 B ≤ J := by
    nlinarith [mul_nonneg w232243 w133326, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) w133326]
  have w493113 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * w758976 B ≤ J := by
    nlinarith [mul_nonneg w232243 w133326, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) w133326]
  have w736467 : (w939421 N q d t u : ℝ) * w758976 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) w133326,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) w133326]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have w281186 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ w758976 B) zero_le_one (by linarith)]
  by_cases w795580 : ∃ f i, ∀ b, w577833 B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := w795580
    have key := w249055 hN B hB y hy f i hfi ξ hξ w786090
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (w715702 B) ≤ w758976 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at w795580
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = w888533 N d (w715702 B) := ⟨_, rfl⟩
  have w146387 : 1 ≤ Q := hQ ▸ w832001 (by omega) d w119855
  have w308868 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (w185402 hN w110546 w119855).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left w767044 (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (w577833 B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact w584291 B (w254510 w) (hB (w254510 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left w281186.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le w146387 (Real.one_le_exp w281186.le)
  have w528665 : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right w308868 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have w009678 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := w795580 (w254510 w) i
    obtain ⟨w296434, hxo⟩ := w639032 B (w254510 w) i (y b)
    have w723147 : w296434 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have w277847 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (w296434 : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have w927555 : w (w296434 : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 w277847)
    have h1 := w347088 w296434 w723147 hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (w254510 w) i b)
      w w927555
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx w528665 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have w490760 : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left w222414 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) w281186,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) w281186.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - w940780 T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', w556396, w313358, w446516⟩ := Nat.find_spec hex
  have w159613 : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - w940780 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [w446516]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have w036682 : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → w940780 T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v w674706 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have w908846 : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact w196700 _ hi
    have w630672 : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (w556396 _ _)
        · rw [Function.update_of_ne hj]
          exact w556396 _ _
      · rw [Function.update_of_ne hx]
        exact w556396 x j
    have w560647 : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := w782857 T (fun _ n => n) a' w674706 r
      rw [← ha''] at h
      omega
    have w647923 : w940780 T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        w940780 T a' := by
      have h := w782857 T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' w674706 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold w940780
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - w940780 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := w159613 a'' w630672 hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have w179849 : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have w941248 : w940780 T' a' = w940780 T a' := by
    rw [hT']
    unfold w940780
    refine Finset.sum_filter_of_ne fun v _ w573381 => ?_
    by_contra h
    push_neg at h
    apply w573381
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have w606045 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have w587115 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨w674706, h2⟩ := (w179849 v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := w795580 (w461042 v) i
    obtain ⟨w296434, hxo⟩ := w639032 B (w461042 v) i (y b)
    have w723147 : w296434 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have w128625 : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [w606045 v]
    have hai : a v i ≠ 0 := by have := w556396 v i; omega
    have hvx : v (w296434 : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (w573381 v w674706 i b).trans (inv_anti₀ w128625 (le_self_pow₀ (w606045 v) hai))
    have h1 := w874517 w296434 w723147 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (w461042 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul w528665 hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 w128625.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ w128625.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp w128625).2 h4
  have w687996 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : w508213 T' a' ≤ 6 * (d : ℝ) * N * J := by
    have w056339 : w508213 T' a' ≤ 2 * w940780 T' a' := by
      unfold w508213 w940780
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v w573381 => ?_
      have h2 := ((w179849 v).1 w573381).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have w344415 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases w346383 : T'.Nonempty
    · obtain ⟨v, w573381⟩ := w346383
      obtain ⟨w674706, h2⟩ := (w179849 v).1 w573381
      have hk := w036682 v w674706 h2
      have w980278 := w587115 v w573381
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) w281186.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have w277847 := mul_le_mul_of_nonneg_right w687996 w281186.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left w222414
              (mul_nonneg (Nat.cast_nonneg _) w281186.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right w016579 w281186.le
      have w694113 : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) w281186.le
      rw [w941248] at w056339
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at w346383
      rw [w346383]
      simp only [w508213, Finset.sum_empty]
      exact mul_nonneg (by positivity) w281186.le
  have hv' : ∀ v ∈ T', ∀ i b, v (w577833 B (w461042 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have w674706 := ((w179849 v).1 hvm).1
    exact (w573381 v w674706 i b).trans
      (inv_anti₀ (pow_pos (by linarith [w606045 v]) _) (pow_le_pow_right₀ (w606045 v) (w556396 v i)))
  have w509596 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - w940780 T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [w941248]; exact w313358
  have hsub : Real.log (w285502 T') ≤ Real.log (w285502 T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (w285502 S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (w606045 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => ((w179849 v).1 w573381).1) fun v _ _ =>
        Real.log_nonneg (w606045 v)
  exact hR N q d t u hN K hd B hB T' w254510 w461042 y hy c a' J hc1 w009678 w795580
    (fun v w573381 => ((w179849 v).1 w573381).2) w587115 horder hw hv' w509596 w736467
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) w251034.down) ξ hξ w786090

end w403962.w560503.w338905
