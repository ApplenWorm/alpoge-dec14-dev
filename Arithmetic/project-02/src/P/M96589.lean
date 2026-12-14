module
public import P.M51870
public import P.M60464

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [w523590 k L]

private theorem w253483 {U V : L} {G : k[X][Y]} (w618899 : w309741 U V G) {P : v921748 k L}
    (hU : P.1 U ≤ 1) : w084503 k U P ≤ G.natDegree - 1 := by
  have hs := v921748.w350113 P hU
  have w029106 : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    w618899.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.v121985 (U - algebraMap k L (P.ev U)) := (P.v456744 w029106).2 hs
  have hle := w626574 w618899.transcendental P (P.ev U)
  rw [← w618899.natDegree_eq] at hle
  have w472461 := (w603569 P w029106 (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at w472461
  rw [w084503, w472461]
  omega

private theorem w444449 {U V : L} {G : k[X][Y]} (w618899 : w309741 U V G) (hsep : w903725 k U)
    (hd : w856334 G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ w943667 k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      w169090 ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (w269440 k U)⁻) := by
  set n := G.natDegree
  set w207723 := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := w618899.v708298
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | w767044
  · rw [zero_mul]
    exact zero_mem _
  have w416294 : U ≠ 0 := by
    rintro rfl
    exact w618899.transcendental isAlgebraic_zero
  have hV := w678845 w416294 w618899.monic hd w618899.aeval_eq_zero
  have w932139 := Finsupp.le_def.1 ((w756711 hG).1 (w749013 w416294 hV hd.v367928))
  have w017120 := Finsupp.le_def.1 ((w756711 w767044).1 hh)
  rw [w756711 (mul_ne_zero w767044 (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := w017120 P
  have a2 := w932139 P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, w042603, w038727 hsep] at a1 a2 ⊢
  rw [P.v232594 w767044 (pow_ne_zero _ hG), ← zpow_natCast, P.w674486]
  have hneg : (w269440 k U)⁻ P = max (-P.v121985 U) 0 := by
    rw [← w042603 (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have w646646 : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.v121985 U := (P.w866371 U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := w001267 P w618899.monic w618899.aeval_eq_zero hU
    have w912953 := w090161 P hU hV' (derivative G)
    have w039175 : 0 ≤ P.v121985 w207723 := (P.w866371 _).2 w912953
    by_cases w926297 : P.1 w207723 = 1
    · have h0 := w966096.w098695 ⟨hU, w926297⟩ w618899.monic w618899.aeval_eq_zero w618899.w477668
      rw [h0] at a1
      nlinarith [mul_nonneg w646646 w039175]
    · have w831345 : 1 ≤ P.v121985 w207723 := (P.v456744 hG).2 (lt_of_le_of_ne w912953 w926297)
      have hdx := w253483 w618899 hU
      have w252118 : w084503 k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left w252118 hm0, mul_le_mul_of_nonneg_left w831345 w646646]
  · have w478509 : P.v121985 U < 0 := lt_of_not_ge (mt (P.w866371 U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (w603569 P w416294 (Int.cast_ne_zero.2 w478509.ne)).2
    change w084503 k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg w646646 a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.v121985 U by omega)]

end Local

namespace w194980

variable {g d : ℕ} {X : w194980 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem w283118 (f : Fin 3 → X.K) :
    w125730 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (w125730 f) := by
  simp [w125730]

omit [Fintype α] in
private theorem w452190 (f : Fin 3 → X.K) :
    w949413 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (w949413 f) := by
  simp [w949413]

private theorem w823088 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.v911682))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem w889952.v075138 (h : X.w889952 e la G) :
    w309741 (algebraMap X.K X.L (w125730 (w816767 e la))) (algebraMap X.K X.L (w949413 (w816767 e la)))
      (G.map (mapRingHom (algebraMap X.F X.v911682))) ∧
    w903725 X.v911682 (algebraMap X.K X.L (w125730 (w816767 e la))) ∧
    w856334 (G.map (mapRingHom (algebraMap X.F X.v911682))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.v911682))) := by
  have h' : w788771 _ _ _ := h
  have h1 := h'.w284285
  have h2 := h'.w346957
  rw [w283118, w452190] at h1
  rw [w283118] at h2
  exact ⟨h1, h2, h'.w639936⟩

theorem w889952.w549917 (hg : 2 ≤ g) (h : X.w889952 e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.w404988 k) :
    ∃ N, X.w383416 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G k s N := by
  have : CharZero X.v911682 := charZero_of_injective_algebraMap (algebraMap X.F X.v911682).injective
  obtain ⟨w618899, hsep, hd⟩ := h.v075138
  obtain ⟨-, w736210, hD0⟩ := h.v915263
  set u := w125730 (w816767 e la)
  set v := w949413 (w816767 e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.v911682)) :=
    Polynomial.map_injective _ (algebraMap X.F X.v911682).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.v911682))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.v416253 hg]
  have w312585 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.v911682)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, w823088]
  have w251653 := w798476 X.v911682 X.L X.transcendental
  have hdu := w567621 X.v911682 X.L X.transcendental u
  have hh := (w616412 w251653 hsep k _).1 (v067581.1 hs)
  have hw := w444449 w618899 hsep hd (by rw [w312585]; exact (_root_.map_ne_zero _).2 w736210) hk hh
  obtain ⟨q, hq, w146431, w221290⟩ := w618899.w165018 hd hsep hw
  rw [hn] at w146431 w221290
  have w999132 : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := w618899.w303945 (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / w093574 X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← w221290, w312585, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (w856334.v074346 (algebraMap X.F X.v911682).injective (hN ▸ w146431)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, w999132, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem w889952.w755230 (h : X.w889952 e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.w383416 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G k s N) (hs : s ≠ 0)
    {P : v921748 X.v911682 X.L}
    (hP : w966096 (algebraMap X.K X.L (w125730 (w816767 e la))) (algebraMap X.K X.L (w949413 (w816767 e la)))
      (G.map (mapRingHom (algebraMap X.F X.v911682))) P) :
    0 ≤ P.v121985 (algebraMap X.K X.L s) + k * w084503 X.v911682 (algebraMap X.K X.L X.x) P := by
  obtain ⟨w618899, hsep, -⟩ := h.v075138
  have w251653 := w798476 X.v911682 X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [w567621 X.v911682 X.L X.transcendental, ← w823088, ← w823088,
    ← derivative_map] at e1
  set w207723 := aevalAeval (algebraMap X.K X.L (w125730 (w816767 e la)))
    (algebraMap X.K X.L (w949413 (w816767 e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.v911682))))
  have hP2 : P.1 w207723 = 1 := hP.2
  have w312585 : P.v121985 w207723 = 0 := by simp [v921748.v121985, hP2]
  have w884677 : w207723 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * w207723 ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ w884677)
  rw [← e1] at hr
  have o := congrArg P.v121985 e1
  rw [P.v232594 (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.v232594 ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ w884677), ← zpow_natCast, P.w674486, ← zpow_natCast, P.w674486, w312585] at o
  have w194282 := (P.w866371 _).2 (w090161 P hP.1
    (w001267 P w618899.monic w618899.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.v911682))))
  have hU := w966096.w098695 hP w618899.monic w618899.aeval_eq_zero w618899.w477668
  have w081924 := congrArg (· P) (w101210 w251653 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, w042603, w038727 w251653, w038727 hsep, hU] at w081924
  have hD : P.v121985 (w093574 X.v911682 (algebraMap X.K X.L X.x) (algebraMap X.K X.L (w125730 (w816767 e la)))) =
      -w084503 X.v911682 (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem w735674 (h : X.w889952 e la G) (h' : X.w889952 e la' G')
    (hcov : X.v665085 e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.w383416 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G k s N)
    (hN' : X.w383416 (w125730 (w816767 e la')) (w949413 (w816767 e la')) G' k s N') : s ∈ X.w404988 k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have w251653 := w798476 X.v911682 X.L X.transcendental
  rw [v067581, w943667, w756711 ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    w042603, w038727 w251653]
  rcases hcov P with hP | hP
  · exact h.w755230 hN hs hP
  · exact h'.w755230 hN' hs hP

omit [Fintype α] in
theorem w184148 (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.w404988 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.w404988 4) : ∃ t : X.F, s = t • s₀ := by
  have w477261 := w091057 (k := X.v911682) (L := X.L) X.transcendental he
  have w795580 : 2 * (w236986 X.v911682 X.L : ℤ) ≤ X.w692453.degree := by
    rw [w414592 hg, X.w858492]
    omega
  set f := s / s₀
  have w827350 : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have w937357 (P : v921748 X.v911682 X.L) : 0 ≤ P.v121985 (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, v921748.v121985]
    obtain ⟨ε, hε, hε0, w366117⟩ := w370199 w795580 {P}
    have w842479 := w366117 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ w169090 (X.w692453 - v749107 P) := by
      by_contra! w264725
      have hle : w169090 X.w692453 ≤ w169090 (X.w692453 - v749107 P) := by
        change w943667 _ _ 4 ≤ _
        rw [← w477261]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 w264725)
      have := Finsupp.le_def.1 ((w756711 hε0).1 (hle hε)) P
      simp [w042603, w842479] at this
    have hmem : algebraMap X.K X.L (e a) ∈ w169090 X.w692453 := by
      change _ ∈ w943667 _ _ 4
      rw [← w477261]
      exact Submodule.subset_span ⟨a, rfl⟩
    have w241822 : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have w284325 : P.v121985 (algebraMap X.K X.L (e a)) ≤ -X.w692453 P := by
      by_contra! hlt
      apply ha
      rw [w756711 w241822, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((w756711 w241822).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          w042603, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          w042603] at this ⊢
        have w167635 : (v749107 P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have w728137 : algebraMap X.K X.L (f * e a) ∈ w169090 X.w692453 := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have w524057 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at w728137
    have := Finsupp.le_def.1 ((w756711 (mul_ne_zero w524057 w241822)).1 w728137) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, w042603,
      P.v232594 w524057 w241822] at this
    omega
  have w672845 : w269440 X.v911682 (algebraMap X.K X.L f) = 0 :=
    (w819055 (Finsupp.le_def.2 fun P => by simpa [w042603] using w937357 P)
      (by rw [w559978]; simp)).symm
  obtain ⟨c, hc⟩ := w823434.1 w672845
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine w510378 (k := X.v911682) (L := X.L) ?_
    have hc1 : algebraMap X.v911682 X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [w827350, ← ht, smul_one_mul]⟩

end w194980

end w439130.w250134
