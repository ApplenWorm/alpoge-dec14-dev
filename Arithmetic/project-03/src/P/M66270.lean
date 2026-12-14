import P.M69078

noncomputable section
namespace w439130.D.w502946
open NumberField Polynomial w439130.D.v697191 w439130.D.w991617

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem w464105 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem w203461 (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have w747348 : j₁ < j₂ + 1 := by exact_mod_cast a1
  have w583709 : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem w083346 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => w203461 w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact w464105
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, w839087, w496850⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at w496850
  refine ⟨j, by rw [hS, Finset.mem_range] at w839087; omega, fun h0 => w496850.2 (Finset.mem_filter.2 ⟨w839087, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact w496850.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨w839087, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem w977590.w173215 {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N w452882) :
    w042895 a N (w569867 w452882) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem w924048 {cr : ℕ → ℕ → ℕ → ℕ} (hs : w452964 cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N w452882) {L : ℝ} (hL : 0 ≤ L)
    (w932139 : ∀ i e, Real.log (max 1 (house (((w452882.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative w452882).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (w254759 : MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (v163401 (w569867 w452882) (derivative (w569867 w452882))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : w351061.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have w428092 : MvPolynomial.map (algebraMap (𝓞 F) F) (w818123 w452882 (derivative w452882)) =
      v163401 (w569867 w452882) (derivative (w569867 w452882)) := by
    rw [derivative_map]
    exact w662468 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative w452882)
  have w023467 := w560924 (w977590.w173215 hG)
  have hh : (w818123 w452882 (derivative w452882)).IsHomogeneous (N * (a * (N - 1))) :=
    w366945 hinj (by rw [w428092]; exact w023467)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (w818123 w452882 (derivative w452882)) with w799076
  have w462405 : Polynomial.aeval t P = 0 := by rw [w799076, w313900, w428092]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply w254759
    rw [w943619 w023467, ← w428092, MvPolynomial.coeff_map, ← w744057 hh, ← w799076,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t w462405)
  rw [Algebra.smul_def] at hy
  have h1 := w382617 hc0 hy hw
  have hlc : w439130.v896959.w168457 P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases w314758 hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have w240261 := hs a N d F hd w452882 (derivative w452882) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (w710145 hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) w932139 hDL e
      have w681963 : P.coeff P.natDegree = (w818123 w452882 (derivative w452882)).coeff e := he
      unfold w439130.v896959.w168457
      rw [leadingCoeff, w681963]
      exact w240261
  linarith

end Root

end w439130.D.w502946

namespace w439130.D
open NumberField Polynomial w439130.D.v697191 w439130.D.w991617 w439130.D.w502946

section w456370
variable {F : Type} [Field F] [NumberField F]
open Module

def w943011 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def w639024 (a N d : ℕ) : ℕ := (a * N + 2) * (w943011 a N d + d + 2)

def w998672 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + w639024 a N d) + 1 + w943011 a N d + w639024 a N d

theorem w044480 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ w943011 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ w639024 a N d * X := by
  have key : n + (1 + n + c) * d + n * w943011 a N d ≤ w639024 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (w943011 a N d) hn
    unfold w639024
    nlinarith
  have w415429 : ((n + (1 + n + c) * d + n * w943011 a N d : ℕ) : ℝ) ≤ w639024 a N d := by
    exact_mod_cast key
  push_cast at w415429
  have hj' : (j : ℝ) ≤ w943011 a N d := by exact_mod_cast hj
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right w143865 hX
  have e2 : (n : ℝ) * j ≤ n * w943011 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' w143865).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * w943011 a N d) * X := by nlinarith
    _ ≤ w639024 a N d * X := mul_le_mul_of_nonneg_right w415429 (by linarith)

theorem w699923 : w351061.ht (0 : F) = 0 := by
  simp [w351061.ht]

theorem w140253 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem w773364 (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem w190955 {cr : ℕ → ℕ → ℕ → ℕ} (hs : w452964 cr) : w310283 (w998672 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set w935025 := w593161 G α β lam with w836095
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have w059498 : ∀ p : w387038 F, 0 ≤ v088786 p := fun p => Finset.sum_nonneg fun _ _ => w091275 _
  have w310810 : 0 ≤ v152075 G := Finset.sum_nonneg fun _ _ => w059498 _
  have w830977 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := w091275 α
  have w814361 := w091275 β
  have w740422 := w059498 lam
  have hX1 : 1 ≤ w935025 := by simp only [w836095, w593161]; linarith
  have w966046 : 0 ≤ w935025 := by linarith
  have hsum : v152075 G + v088786 lam + w351061.ht α + w351061.ht β ≤ w935025 := by simp only [w836095, w593161]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := w943011 a N d with w094489
  set K0 := w639024 a N d with w950928
  have w672386 : ((w998672 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [w998672, w094489, w950928]
    push_cast
    ring
  have w362347 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have w577001 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have w632629 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have w282075 : (0 : ℝ) ≤ (w998672 cr a N d : ℝ) * w935025 := by positivity
  have w617371 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg w362347 (by positivity)
  have w171091 : (K0 : ℝ) * w935025 ≤ (w998672 cr a N d : ℝ) * w935025 := by
    refine mul_le_mul_of_nonneg_right ?_ w966046
    rw [w672386]
    linarith only [w617371, w632629]
  have w225890 : (J : ℝ) * w935025 ≤ (w998672 cr a N d : ℝ) * w935025 := by
    refine mul_le_mul_of_nonneg_right ?_ w966046
    rw [w672386]
    linarith only [w617371, w577001]
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w588376 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : w387038 F).coeff e = 0 := fun e => by simp
  have w486323 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases w846707 : t = 0
  · left
    rw [w846707, w699923]
    exact w282075
  have w594103 := w560924 hD.form
  have w647932 := w253874 hD
  obtain ⟨j, w061180, w226671, w192477⟩ := w083346 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (v163401 G (derivative G))) (w583992 w594103 w647932)
  have w138800 : j ≤ J := w061180.trans (by
    rw [hd, w094489, w943011]
    exact Nat.add_le_add_left (w496658 w594103) _)
  have w827809 : MvPolynomial.eval ![-(j : F), 1] (v163401 G (derivative G)) ≠ 0 := by
    rwa [w450815] at w226671
  have w627974 : (j : ℝ) ≤ J := by exact_mod_cast w138800
  have w252530 : (j : ℝ) * Real.log 2 ≤ J * w935025 :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul w627974 w203211 w588376 w632629
      _ ≤ J * w935025 := mul_le_mul_of_nonneg_left hX1 w632629
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w192477 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have w268762 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ w846707]; ring
    rw [e]
    exact mul_ne_zero w846707 hu0
  have w276472 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff w846707, add_mul, inv_mul_cancel₀ w846707],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := w192477 w
    rw [w276472, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have w106091 := (w439130.F.w872210 F (t⁻¹ + (j : F))).2.2.1
  have w490386 := (w439130.F.w872210 F t).2.2.1
  have w439820 : w351061.ht (t / (1 + (j : F) * t)) ≤ w351061.ht t + j * Real.log 2 := by
    rw [w276472, w106091]
    have := w041655 t⁻¹ j
    rwa [w490386] at this
  have w686100 : w351061.ht t ≤ w351061.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [w276472, w106091]
    have := w478525 (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, w490386] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := w893390 (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := w893390 lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, w881370, w731926, w016268⟩ := w893390 (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) w881370
  have w118301 : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with w726349
  have w307600 : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have w956550 : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have w330732 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := w956550 m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (w307600 _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have w133507 : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := w956550 m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (w307600 _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have w372585 : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := w956550 m₃ _ (w731926 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (w307600 _) h
  have w813496 : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := w956550 m₃ _ (w731926 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (w307600 _) h
  have w496657 : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * w935025 := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * w351061.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * v152075 G := by
      rw [Finset.sum_sigma, v152075, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [v088786, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * w351061.ht (lam.coeff e) = finrank ℚ F * v088786 lam := by
      rw [v088786, Finset.mul_sum]
    have w694113 : ∑ i : Fin 2, (finrank ℚ F : ℝ) * w351061.ht (![α, β] i) =
        finrank ℚ F * (w351061.ht α + w351061.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [w694113, hdR] at w016268
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum w579870
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at w016268
    linarith only [this, hl₁, hl₂, w016268]
  have w740289 : ∀ x : F, w351061.ht x ≤ w935025 → Real.log (max 1 (house x)) ≤ d * w935025 := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := w723253 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx w579870)
  have w568790 : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * w935025 := by
    intro i e
    refine w740289 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc w351061.ht ((G.coeff i).coeff e) ≤ v088786 (G.coeff i) :=
            Finset.single_le_sum (f := fun e => w351061.ht ((G.coeff i).coeff e)) (fun _ _ => w091275 _) he
          _ ≤ v152075 G := Finset.single_le_sum (f := fun i => v088786 (G.coeff i)) (fun _ _ => w059498 _) hi
          _ ≤ w935025 := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, w699923]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, w699923]
      linarith
  have w803139 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * w935025 := by
    intro e
    refine w740289 _ ?_
    by_cases he : e ∈ lam.support
    · calc w351061.ht (lam.coeff e) ≤ v088786 lam :=
          Finset.single_le_sum (f := fun e => w351061.ht (lam.coeff e)) (fun _ _ => w091275 _) he
        _ ≤ w935025 := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, w699923]
      linarith
  have w882616 : Real.log (max 1 (house α)) ≤ d * w935025 := w740289 α (by linarith)
  have w971392 : Real.log (max 1 (house β)) ≤ d * w935025 := w740289 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at w330732 w133507 w372585 w813496 w496657 hm1 w118301
  have w551255 : (m : ℝ) ≤ Real.exp (d * w935025) := (Real.log_le_iff_le_exp (by positivity)).1 w496657
  have w707638 : ∀ i, (G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := w136931 (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [w754740] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (w307600 m) (e 0 + e 1 - 1)) (w330732 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨w452882, w498175⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (w707638 i))
  have w387192 : w569867 w452882 = G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F) := w498175
  obtain ⟨w359168, w069379⟩ := RingHom.mem_range.1 (w136931 lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (w307600 m) (e 0 + e 1 + 1)) (w133507 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem w372585 (R.mul_mem (w307600 j) w813496))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 w813496
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have w792779 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have w196031 : v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) := by
    rw [w387192, w069379, hα₁', w792779]
    exact w761238 hD w118301 (j : F)
  have w736285 : w977590 a N w452882 := w032341 RingOfIntegers.coe_injective (w042895.w794376 w196031.form)
  have w870431 : v163401 (w569867 w452882) (derivative (w569867 w452882)) =
      w702063 (m : F) (j : F) (v163401 G (derivative G)) := by
    rw [w387192]
    exact w160341 hD.form.monic _ _
  have w254759 : MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
    rw [w870431, w393570, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      w119904 w594103]
    exact mul_ne_zero (pow_ne_zero _ w118301) w827809
  have w573381 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have w113279 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (v163401 (w569867 w452882) (derivative (w569867 w452882))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (v163401 G (derivative G)) := by
    rw [w870431, w393570, w573381, w119904 w594103]
  have w167635 : (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [w387192, w233419 hD.form (m : F) (j : F) s t w268762, hst, mul_zero]
  have w371489 : ∀ i e, (((w452882.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i).coeff e := by
    intro i e
    rw [← w387192, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have w075897 : ∀ i e, Real.log (max 1 (house (((w452882.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * w935025 := by
    intro i e
    rw [w371489, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := w407455 (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (w568790 i)
        w496657 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (w044480 hn (by omega) w138800 hX1)
    · have hle : house (((w702063 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            w016771]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [w171628]
          · rw [w016771]
            exact zero_le_one
      rw [w140253 hle]
      positivity
  have w514489 : ∀ e, Real.log (max 1 (house ((w359168.coeff e : 𝓞 F) : F))) ≤ K0 * w935025 := by
    intro e
    have hce : ((w359168.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * w702063 (m : F) (j : F) lam).coeff e := by
      rw [← w069379, MvPolynomial.coeff_map]
    rw [hce]
    have h := w407455 hD.w605702 m j 2 hm1 (by positivity) w803139 w496657 e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (w044480 (by omega) (by omega) w138800 hX1)
  have w152759 : ∀ x : F, Real.log (max 1 (house x)) ≤ d * w935025 → house ((m : F) * x) ≤ Real.exp (2 * (d * w935025)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * w935025) * Real.exp (d * w935025) := by
          rw [w773364]
          exact mul_le_mul w551255 (w803720 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * w935025)) := by rw [← Real.exp_add]; ring_nf
  have w450802 := w044480 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) w138800 hX1
  push_cast at w450802
  have w225469 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * w935025 := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * w935025)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * w935025)) + j * Real.exp (2 * (d * w935025)) := by
            rw [w773364]
            exact add_le_add (w152759 α w882616) (mul_le_mul_of_nonneg_left (w152759 β w971392) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * w935025)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * w935025)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * w935025)) := (Real.exp_add _ _).symm
    refine (w970215 (by positivity) h).trans ?_
    linarith only [w450802]
  have w480332 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * w935025 := by
    rw [w792779]
    refine (w970215 (by positivity) (w152759 β w971392)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [w450802, this]
  have w496057 : (K0 : ℝ) * w935025 ≤ (N + K0) * w935025 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left w595136) w966046
  have w826361 : ∀ i e, Real.log (max 1 (house ((((derivative w452882).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * w935025 := by
    intro i e
    rw [w970786, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * w935025) := by
        have e1 : ((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [w773364, Real.exp_add]
        refine mul_le_mul ?_ (w803720 (w075897 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (w970215 (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * w935025 := le_mul_of_one_le_right w595136 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [w736285.deg]; omega), w486323, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, w016771]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (v163401 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (v163401 (w569867 w452882) (derivative (w569867 w452882))) = 0 := by
      rw [w113279, hz, mul_zero]
    have w432456 := w924048 hs hd w736285 (L := (N + K0) * w935025) (by positivity)
      (fun i e => (w075897 i e).trans w496057) w826361 w254759 hz' hw'
    rw [w672386]
    have h3 := mul_le_mul_of_nonneg_left hX1 w362347
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * w935025) = cr a N d + cr a N d * N * w935025 + cr a N d * K0 * w935025 := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * w935025 =
        cr a N d * w935025 + cr a N d * N * w935025 + cr a N d * K0 * w935025 + w935025 + J * w935025 + K0 * w935025 := by ring
    have w888088 : (0 : ℝ) ≤ K0 * w935025 := mul_nonneg w577001 w966046
    rw [e2]
    linarith only [w686100, w432456, w252530, h3, w203211, hX1, e1, w888088]
  · right
    refine ⟨w452882, α₁, β₁, w359168, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), w736285, w196031,
      fun i e => (w075897 i e).trans w171091, w225469.trans w171091, w480332.trans w171091, fun e => (w514489 e).trans w171091, w254759,
      ?_, w167635, by linarith only [w686100, w252530, w225890], by linarith only [w439820, w252530, w225890], hw'⟩
    rw [w113279]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero w118301 w268762)) hz

end w456370

end w439130.D
