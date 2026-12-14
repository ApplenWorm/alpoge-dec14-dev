import P.M48713
import P.M71643
import P.M77500
import P.M18122
import P.M35472

noncomputable section
namespace w439130.w660845.w118774
open NumberField Polynomial IntermediateField Module w845435 D

theorem w506665 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (w736210 : G ≠ 0) : ∃ κ ≤ G.totalDegree, (w487488 G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have w713276 : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ w736210 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, w490760⟩ := Finset.exists_mem_eq_sup G.support w713276 (fun s ↦ s.sum fun _ e ↦ e)
  have w841092 : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := w490760
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (w487488 G N).coeff (d 0) = G.coeff d := by
    rw [w487488, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos w841092, coeff_monomial, if_pos rfl]
    · intro b _ w700477
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply w700477
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : w487488 G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have w795580 : (w487488 G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := w198534 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra w264725
  push_neg at w264725
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (w487488 G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact w264725 k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem w957373 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have w954294 : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) w954294
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem w306840 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have w954294 : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have w247376 : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have w661119 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have w911930 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have w463900 : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have w453616 : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have w573381 : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have w889214 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul w247376 hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem w611980 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : w845435.v686540 P n Λ) (hΛ : Λ ≤ Λ') : w845435.v686540 P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem v537254 (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra w340002 Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (w115161 : ∀ w097175, Real.log (max 1 (house ((G₀.coeff w097175 : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : w895891 (MvPolynomial.map i G) x y) :
    ∃ (M : v827334 K δ Λ) (C : w569116 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.w597018 i C (algebraMap w340002 Ω (i a₀) * y) ∧ w052118 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → v080867 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, w432456⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with w388461
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have w982931 : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have w839783 : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [w388461, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have w857105 : Irreducible (MvPolynomial.map f G₀) := by
    rw [w839783]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr w982931)).map MvPolynomial.C)).mpr hirr
  have w993891 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [w839783, map_mul, w432456, mul_zero]
  have w446495 : G₀ ≠ 0 := fun h ↦ w857105.ne_zero (by rw [h, map_zero])
  have w522544 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with w902749
  have hN1 : 1 ≤ N := by
    by_contra h0
    have w595136 : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp w595136
    rw [hc0, MvPolynomial.map_C] at w857105
    by_cases hz : f (G₀.coeff 0) = 0
    · exact w857105.ne_zero (by rw [hz, map_zero])
    · exact w857105.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans w522544
  obtain ⟨κ, w215666, ha0⟩ := w506665 G₀ w446495
  set a₀ : 𝓞 K := (w487488 G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := w381272 G₀ N a₀ κ with hg
  obtain ⟨w295639, w469849⟩ := w173390 G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have w446516 : w052118 g N := w832246 G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap w340002 Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have w000881 : MvPolynomial.eval₂ ((algebraMap w340002 Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap w340002 Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, w993891]
  have w107972 : g.eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp f) (x - κ * y)) (algebraMap w340002 Ω (f a₀) * y) = 0 := by
    have h := w767951 ((algebraMap w340002 Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, w000881, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have w592256 := w666885 f g w295639 x y (f a₀) hA κ hx w107972
  have w258076 := w464133 x y (f a₀) hA κ hxy
  have w475199 := w549377 f G₀ N κ hN1 le_rfl hA w857105
  have w392273 : MvPolynomial.aeval ![x - κ * y, algebraMap w340002 Ω (f a₀) * y] (w431179 (g.map (mapRingHom f))) = 0 := by
    rw [w242303]
    exact w107972
  obtain ⟨C', w997738, w051405⟩ := w973904 _ _ _ 0 w592256 w258076 w392273 w475199
  have w617716 : C'.v838020 = N := by
    rw [w051405, w268822, natDegree_map_eq_of_injective hfK, w469849]
  have heq : w340002⟮x - κ * y⟯ = w340002⟮C'.t⟯ := by
    rw [w997738, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self w340002 (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self w340002 _)
  have hfin : FiniteDimensional w340002⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : w563048.V.w523590 w340002 Ω := ⟨⟨x - κ * y, w592256, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w340002 Ω).injective
  have hsep : w655421.w903725 w340002 (x - κ * y) := ⟨w592256, inferInstance⟩
  let C : w569116 Ω := ⟨x - κ * y, w592256, hfin, w655421.w093574 w340002 (x - κ * y), w655421.w853243 hsep⟩
  have w713593 : C.v838020 = N := by
    show finrank w340002⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact w617716
  have w449718 : Function.Injective (aeval C.t : w340002[X] →ₐ[w340002] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap w340002 Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap w340002 Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact w107972
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.v838020 := by
    rw [natDegree_map_eq_of_injective hfK, w469849, w713593]
  have w406520 := w672083 C (g.map (mapRingHom f)) (w295639.map _) _ hp0 hpdeg w258076
  rw [Polynomial.map_map] at w406520
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with w706792
  have w262360 : 0 ≤ L₀ := by positivity
  have hE : ∀ w097175, house ((G₀.coeff w097175 : 𝓞 K) : K) ≤ Real.exp L₀ := fun w097175 ↦ by
    have h := w115161 w097175
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have w168020 : N ≤ δ := w522544
  obtain ⟨w820797, hgs⟩ := w712293 G₀ hN1 w168020 le_rfl w215666 (Real.one_le_exp w262360) hE
  set w808137 : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with w287275
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have w429117 : 1 ≤ w808137 := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp w262360
    rw [w287275]; nlinarith
  have w837082 : Real.log w808137 ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [w287275, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set w438831 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with w105246
  have w330593 : 0 ≤ w438831 := by positivity
  have w472398 : (2 * δ + 2 : ℕ) * Real.log w808137 ≤ w438831 := by
    have h := w957373 δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log w808137 := Real.log_nonneg w429117
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log w808137 ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left w837082 (by positivity)
      _ ≤ w438831 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ w438831 := fun k j ↦ by
    have h1 := (w312155 g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (w808137 ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ w429117) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log w808137 := Real.log_pow _ _
      _ ≤ w438831 := w472398
  have w064753 : Real.log (max 1 (house (a₀ : K))) ≤ w438831 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log w808137 := Real.log_le_log (by positivity) (max_le w429117 w820797)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log w808137 := le_mul_of_one_le_left (Real.log_nonneg w429117) (by
          push_cast; linarith)
      _ ≤ w438831 := w472398
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [w469849]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := w446516 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, w358853, hΔ, w229532, w100447⟩ := w648147 g δ w438831 w330593 w295639 (by rw [w469849]; exact hN1)
    (by rw [w469849]; exact w168020) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), w449718.comp hfK, w406520⟩
  have w453616 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (w438831 + 1) := by positivity
  obtain ⟨R, w314536, w184270, w168236⟩ := w228153 Δ (2 * δ ^ 3) _ w453616 hΔ w100447
  have w471838 := w306840 δ d hδ1 hd H hH
  have w099661 : ((δ : ℝ) + 2) ^ 3 * (w438831 + 1) ≤ Λ := by
    have w823810 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg w453616 w823810) hn
    linarith
  have w397595 : w438831 ≤ ((δ : ℝ) + 2) ^ 3 * (w438831 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have w561839 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (w438831 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    w471838.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have w945891 : w845435.v686540 g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [w469849]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (w397595.trans w099661)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [w469849]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have w475648 : w052118 g g.natDegree := by rw [w469849]; exact w446516
  refine ⟨⟨g, B, Δ, R, w295639, by rw [w469849]; exact w168020, hw, w358853, hΔ, w314536, w184270,
    ⟨w945891, w611980 w229532 w099661, w611980 w100447 w099661, w611980 w168236 w561839⟩⟩,
    C, κ, a₀, w215666.trans w168020, ha0, w064753.trans (w397595.trans w099661), rfl, ⟨w107972, w258076, w713593.trans w469849.symm⟩,
    w475648, ?_⟩
  intro P hP
  have h := w767951 (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have w215382 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [w215382, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.w439130.w660845.w592858 : w118774 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, w115161⟩ := w768373 G δ H hδ hH
  have w152520 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show w351061.ht (0 : K) = 0 by simp [w351061.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have w005553 : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact v537254 δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H w152520 _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    w005553 w115161 hδ hgen

end w439130.w660845.w118774
