module
public import P.M35475
public import P.M45926
public import P.M62835

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Polynomial

def w015312 (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def w331184 (d : ℕ) : ℕ := 2 * d * w015312 d

variable {K : Type} [Field K] [NumberField K]

private theorem w182298 (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have w573381 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ w573381
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem w136906 (v : FinitePlace K) (γ : K) :
    v γ ≤ w369295 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold w369295
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem w776794 (v : FinitePlace K) (γ : K) :
    w369295 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ w126728 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := w643923 (F := K) ![γ]
  have hfin : w369295 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, w369295 u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (w059262 v ![γ]))
      (Finset.one_le_prod₀ fun u _ => w059262 u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, w467041 w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (w064764 w ![γ])
  unfold w126728
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((w059262 v ![γ]).trans hfin)) hinf)

private def w970388 (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem w564157 (d C : ℕ) :
    (w970388 d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold w970388
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem w439224 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ w970388 d C) :
    p.natDegree ≤ d := by
  unfold w970388 at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem w372851 {d C : ℕ} (p : ℤ[X]) (w795580 : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ w970388 d C := by
  unfold w970388
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le w795580)).symm

open scoped Classical in
private def w117262 (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (w970388 d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem w589204 (d C : ℕ) :
    (w117262 K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold w117262
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (w439224 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (w564157 d C)

private theorem w960013 {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ w117262 K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, w372851 _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← w159613]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [w159613, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x

private theorem w004994 {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem w011300 : w059143 w331184 := by
  classical
  intro K _ _ d hd γ w528902 w432456
  subst hd
  have w372449 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have w767044 : 0 ≤ w819823 ![γ] := w355536 _
  have hE : (Module.finrank ℚ K : ℝ) * w819823 ![γ] =
      Real.log (w126728 (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold w819823 v818239
    rw [mul_div_cancel₀ _ w372449.ne']
  have hN1 : (1 : ℝ) ≤ (w015312 (Module.finrank ℚ K) : ℝ) := by
    unfold w015312; exact_mod_cast Nat.le_add_left 1 _
  have hC : (w331184 (Module.finrank ℚ K) : ℝ) * w819823 ![γ] =
      2 * ((w015312 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * w819823 ![γ])) := by
    unfold w331184; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have w183926 := w182298 γ hint
    by_contra hlt
    push_neg at hlt
    have w474377 : 0 ≤ (Module.finrank ℚ K : ℝ) * w819823 ![γ] := mul_nonneg w372449.le w767044
    have w740289 : (w015312 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * w819823 ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) w474377
      linarith
    have w462571 : ∀ k : Fin (w015312 (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := w064290 K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (w015312 (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * w819823 ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * w819823 ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk w474377).trans w740289)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (w015312 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra w713276
      have hne' : (a : ℕ) ≠ b := fun h => w713276 (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact w432456 _ (by omega) (w004994 w528902 (by omega) hab)
      · exact w432456 _ (by omega) (w004994 w528902 (by omega) hab.symm)
    have hcard : w015312 (Module.finrank ℚ K) ≤
        (w117262 K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (w015312 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => w960013 (w183926.pow _) (w462571 k)) hinj.injOn
      simpa using this
    have hle := w589204 (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold w015312 at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, w573381⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at w573381 ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ w573381
    have hR : (2 : ℝ) ≤ w126728 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((w136906 v γ).trans (w776794 v γ))
    have w463900 : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * w819823 ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have w474377 : 0 ≤ (Module.finrank ℚ K : ℝ) * w819823 ![γ] := mul_nonneg w372449.le w767044
    have hm := mul_le_mul_of_nonneg_right hN1 w474377
    rw [hC]
    linarith [Real.log_two_gt_d9]

end w439130.v447140.v804606
