module
public import P.M97651
public import P.M63513
public import P.M96589

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem Frame.w916623 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.v702672 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.v702672 D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.w587001 _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem w780072 {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, w693447⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, w693447, hu⟩

private theorem Frame.w140798 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.v702672 ((p.natDegree - j) * D) (p.coeff j)) : η.v702672 D u := by
  refine ⟨w780072 hp (fun i => (hc i).1) hu, ?_⟩
  have w432456 : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine w780072 ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) w432456
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem w272621 {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem w687181 {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem w938407 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : w483981 ι → R)
    (v : v189202 ι) : (w473284 r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold v370472.w379305
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.w677607 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.v702672 D (algebraMap F K c) := by
  simpa using Frame.w877441 (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e)

theorem w658001 (η : s.w114624) : (C.v761929 η).v838020 = s.σ.w095456 * s.w044206 η :=
  C.w821959 η

theorem w947196 (η : s.w114624) : (C.v761929 η).v838020 ≤ s.σ.w095456 * s.β.d := by
  rw [C.w658001]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem w119095 : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem w457791 (η : s.w114624) : (C.v761929 η).v702672 1 (C.w940468 (s.w702092 η)) := by
  rcases η with c | w
  · have h := Frame.w877441 (η := C.v761929 (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.v761929 (.inr w)).T
  set x := C.w940468 s.σ.w827718
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.w119095
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have w795580 := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.w140798 (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [w795580, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.v761929 (.inr w)).v702672 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.w877441 (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.w677607 _ _

theorem w534505 (η : s.w114624) : (C.v761929 η).v702672 1 (C.w225255 (s.w702092 η)) := by
  have hx := C.w457791 η
  have w618899 := (C.w400542 (s.w702092 η)).w342427
  have hd := (C.w400542 (s.w702092 η)).w641877 s.σ.two_le
  have hn := (C.w400542 (s.w702092 η)).v416253 s.σ.two_le
  refine Frame.w140798
    (p := (C.G (s.w702092 η)).map (aeval (C.w940468 (s.w702092 η))).toRingHom) (w618899.monic.map _) ?_ fun j => ?_
  · rw [← w272621]
    exact w618899.aeval_eq_zero
  · rw [w618899.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.w916623 hx (hd.w568967 j)

theorem w799256 (η : s.w114624) : (C.v761929 η).v702672 s.w682452 (C.w906116 η) := by
  rcases η with c | w
  · have hd := ((C.w400542 c).w641877 s.σ.two_le).v367928
    have hp : (C.v761929 (.inl c)).v702672 (8 * s.σ.g - 8 - 1) (C.v969489 c) :=
      Frame.w284236 (C.w534505 (.inl c)) hd
    refine (hp.pow s.σ.w095456).mono ?_
    unfold w119141.w682452 v088177.w095456
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.w877441 ((w938407 _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem w362013 {l : HeightOneSpectrum (𝓞 X.F)} {η : s.w114624}
    (hη : η ∈ w467293 (C.w129725 l)) : C.w906116 η ∈ (C.v761929 η).v942309 l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : w473284 (v370472.w252216 C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold v370472.w379305
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact w687181 (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact w687181 (hw.2.2.2.2 m hm).2
  refine Frame.w708562 (η := C.v761929 (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem w445987 {v : InfinitePlace X.F} {η : s.w114624} (hη : η ∈ w467293 (C.w110820 v))
    (B : ℕ) : (C.v761929 η).v232916 v B (C.w906116 η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.v761929 (.inr w)).w672627 (v := v) (B := B) (C.w906116 (.inr w))
  obtain ⟨j, -, hφ1, w692752⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : w483981 (Fin s.β.r)) (hq : q ∈ C.w110820 v) : v (v370472.w252216 C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.v761929 (.inr w)).T (w473284 (v370472.w252216 C.a) w))‖ ≤ _
  rw [w473284, v370472.w617463, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := w698744 j
  unfold v370472.w379305
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, w692752, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, w692752, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem w954116 (w : v189202 (Fin s.β.r)) (P : v921748 X.v911682 X.L)
    (hP : P.1 (algebraMap X.K X.L (C.v761929 (.inr w)).T) ≤ 1) :
    P.v121985 (algebraMap X.K X.L (C.v761929 (.inr w)).T -
        algebraMap X.v911682 X.L (P.ev (algebraMap X.K X.L (C.v761929 (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.v761929 (.inr w)).T)) (w473284 (v370472.w252216 C.a) w) = 0 := by
  set x := C.w940468 s.σ.w827718
  set w177507 := algebraMap X.K X.L (C.v761929 (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.v911682 X.L
  set κ := algebraMap X.F X.v911682
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have w890153 (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have w713276 (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (w713276 _ _ (Ne.symm w.2.1))
  have hT : w177507 = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, w890153, w890153]
  have hconst (z : X.v911682) : P.1 (ι z) ≤ 1 := (P.w866371 _).1 (by rw [P.w621130])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * w177507 + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.w119095
    have hlt : (Polynomial.C (Polynomial.X : X.v911682[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine w001267 P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [w272621, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have w036682 : w177507 - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have w000881 : P.ev w177507 = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.w362701 ?_
    rw [w036682, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.w350113 htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [w000881, hi, w473284, v370472.w617463, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold v370472.w379305 v370472.w252216
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := w713276 i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have w610183 := w713276 _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii w610183 ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.v121985 (t - ι (P.ev t)) = 1 at h1
    have w846707 : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [v921748.v121985] at h1
    rw [w000881, w036682, P.v232594 (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) w846707, P.w621130, zero_add, h1]

private theorem w247436 (η : s.w114624) {k : ℕ} {f : X.K} (hf : f ∈ X.w404988 k) :
    (C.v761929 η).v702672 (k * s.w682452) ((C.v761929 η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.w418707 X.v911682 X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.w898769, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | w029106
      · simp [v921748.v121985]
      have h := (w756711 ((_root_.map_ne_zero _).2 w029106)).1 (v067581.1 hf)
      simpa [w042603] using h P
    obtain ⟨N, hN⟩ := (C.w400542 c).w549917 s.σ.two_le hk hf
    have hd : w093574 X.F X.x (C.w940468 c) * w093574 X.F (C.w940468 c) X.x = 1 := by
      rw [mul_comm]
      exact (C.w933641 (.inl c)).2
    have w789389 : (C.v761929 (.inl c)).triv k f = aevalAeval (C.w940468 c) (C.w225255 c) N := by
      change f * (C.v969489 c ^ s.σ.w095456 * w093574 X.F (C.w940468 c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.w095456 k, ← mul_assoc]
      change f * C.v969489 c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [w789389]
    refine (Frame.w284236 (C.w534505 (.inl c)) hN.w641877).mono ?_
    unfold w119141.w682452 v088177.w095456
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.w007702 X.v911682 X.L X.transcendental (Λ := w473284 (v370472.w252216 C.a) w)
      rfl ?_ (C.w954116 w) hf
    refine (w938407 _ w).trans ?_
    rw [Fintype.card_fin]
    unfold w119141.w682452
    omega

theorem w728106 (hT : w177396) (k : ℕ) :
    (C.w215121 hT).w026892 (X.w404988 k) k (s.σ.w095456 * s.β.d) (k * s.w682452) :=
  ⟨C.w947196, fun η _ hf => C.w247436 η hf⟩

theorem w214601 {f : w962455 s.σ.g → X.K} (hf : ∀ i, f i ∈ X.w404988 i.1.1) (η : s.w114624)
    (c : w852238 s.σ.g) :
    (C.v761929 η).v702672 ((8 * s.σ.w095456 + 2) * s.w682452) (C.w116414 f η c) := by
  have hp : 1 ≤ s.w682452 := by
    unfold w119141.w682452
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.w095456 + 2 := by omega
  rcases c with i | b
  · refine (C.w247436 η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.w534505 η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.w799256 η).mono (Nat.le_mul_of_pos_left _ (by omega))

end w433795

end w439130.w250134
