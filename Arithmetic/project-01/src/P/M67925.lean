module

public import P.M03648
public import P.M82996
public import P.M21302

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257

open MvPolynomial w439130.V.w618655 Fintype w439130.w364882 w439130.w611278.w960669.w827218

private theorem w419884 {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ v064536 v)
    (hgen : ∀ F ∈ v064536 v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := w006047.w155973 P
    have w431276 : Q ∈ v064536 v := by
      rw [v064536, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q w431276
    have w428092 : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) w428092
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem w847821 {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem w599319 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : v992012 g a) :
    w596923 g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact w006047.w231464 g

private theorem w229529 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : v992012 g a) (hg : 1 ≤ g) :
    w596923 g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact w006047.w231464 g

private theorem w444646 {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : v992012 g c) (hP : w596923 g' P) :
    w596923 (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact w558296 hc (hP.2 k)

private theorem w173785 {σ : Type} (j : σ) :
    w596923 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := w006047.w721313 (σ := σ) j
  have h1 : v992012 1 (1 : MvPolynomial σ ℤ) := by
    simpa using w006047.w191211 (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : v992012 1 (-(X j : MvPolynomial σ ℤ)) := (w951798 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using w006047.w231464 1

theorem w781232 (w821411 : w741474) (w144644 : w299583)
    (w840653 : w993573) : w795571.v612257 := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨w571516, -⟩, -⟩, -, ⟨w831082, -, -, -, -, w496660⟩, -, -, -⟩ := hT
  obtain ⟨w240261, w172889, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.w324033 h le_rfl
  let E' : w198150 := w198150.mk L (Fin (n + 2)) (w762582 C) C.indep
  let w579066 : Option (Fin (n + 2)) → L := fun o => o.elim C.y (w762582 C)
  have w298432 : C.F.eval₂ (aeval (w762582 C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have w726112 : w854558 (2 * s + 1) (w762582 C) C.y :=
    w006047.w626173 _ C.F C.monic w172889 w298432
  have hw0 : E'.w889322 (G s) w579066 := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact w968506 hs1 w726112
      · exact w968506 (by omega) (w385598 (w762582 C) j)
  obtain ⟨z, w191572, hz, w477261⟩ := w496660 E' (G s) (Option (Fin (n + 2))) w579066 hw0
  let w959722 : β × α × α → L := fun q => (C.lead : L) * w335257 ρ θ u (w223371 T w) q
  choose w376745 w810431 w146682 w002133 using C.integral
  have w197317 : ∀ x ∈ IntermediateField.adjoin (gen (w762582 C)) {C.y}, x ∈ gen w579066 := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (w762582 C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (w762582 C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have w936292 : ∀ q, w959722 q ∈ gen w579066 := by
    intro q
    apply w197317
    have hl := C.w151690.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have w131962 : ∀ j, w762582 C j ∈ w978860 w579066 := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ w978860 w579066 := Algebra.subset_adjoin ⟨none, rfl⟩
  have w087005 : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (w762582 C)).toRingHom x = 0 → IsIntegral (w978860 w579066) x := by
    intro W x w939007 hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* w978860 w579066 :=
      (aeval fun j => (⟨w762582 C j, w131962 j⟩ : w978860 w579066)).toRingHom
    have hφ : (algebraMap (w978860 w579066) L).comp φ = (aeval (w762582 C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, w939007.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim w959722 z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.v904578 hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.v904578 h1 (hG.up ha (by norm_num))
    exact hG.v707039 (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (w978860 fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ w854558 (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨w936292 q, w087005 _ _ (w810431 q) (w002133 q), w968506 ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (w006047.w626173 _ _ (w810431 q) (w146682 q) (w002133 q))⟩
    · exact ⟨(hz i).1, (hz i).2, w968506 h23 (w191572.2.2 i)⟩
  obtain ⟨N, P, W, w595136, w729679, w014420, w755951⟩ := w821411 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.w016201 3 s)) hκ
    C.monic (w979175 (hG.w016201 3 s) w172889) C.minimal hx
  have w136756 : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [w136756] at w729679 w755951
  have hP1 : ∀ l, (P l).eval₂ (aeval (w762582 C)).toRingHom C.y = (N : L) *
      aeval (w762582 C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (w755951 l).2.2.2.1
  have w537358 : ∀ l, (W l).eval₂ (aeval (w762582 C)).toRingHom ((N : L) * x l) = 0 := fun l => (w755951 l).2.2.2.2
  obtain ⟨w954294, hdb⟩ := w840653 (Fin (n + 2)) s C.wt C.F C.monic w172889 C.homogeneous
  set w739387 := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with w159060
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * w739387
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast w595136.ne') w014420
  have w589237 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul w954294
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have w579870 : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at w298432
    simp at w298432
  have w993467 : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl w579870)
    have hmem : Polynomial.C w739387 ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [w159060, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * w739387) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have w200276 : aeval (w762582 C) D = (N : L) * aeval (w762582 C) w739387 := by simp [D]
  have w564942 : aeval (w762582 C) D ≠ 0 := w847821 C.indep hD0
  let w858513 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let w475920 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim w376745 (fun i => W (Sum.inr i))))
  let w540490 : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (w762582 C) (fun o => o.elim C.y (Sum.elim w959722 (fun i => (N : L) * z i)))
  have w247319 : ∀ k, w021680 C (w858513 k) = aeval (w762582 C) D * w540490 k := by
    rintro (j | _ | q | i)
    · simp [w021680, w858513, w540490]
    · simp [w021680, w858513, w540490]
    · change (P (Sum.inl q)).eval₂ (aeval (w762582 C)).toRingHom C.y = aeval (w762582 C) D * w959722 q
      rw [hP1, w200276]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (w762582 C)).toRingHom C.y =
        aeval (w762582 C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, w200276]
      have hc : (aeval (w762582 C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (w762582 C) w739387 * z i) = (N : L) * aeval (w762582 C) w739387 * ((N : L) * z i)
      ring
  have hquot : ∀ k, w021680 C (w858513 k) / aeval (w762582 C) D = w540490 k := fun k => by
    rw [w247319, mul_div_cancel_left₀ _ w564942]
  have w974735 : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have w285842 : v992012 (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    w961192 _ (by rw [Int.natAbs_natCast]; exact w729679.trans Nat.lt_two_pow_self.le)
  have w376869 : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.w397981 s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.v904578 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.v904578 h1 h2) (by norm_num)
  have w826361 : v992012 (G^[44] s) D :=
    w175792 (hG.v707039 le_rfl w376869) (w558296 w285842 (w175792 le_rfl hdb))
  have w237176 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.w397981 s) (by norm_num))
  have hgb : ∀ k, w596923 (G^[45] s) (w858513 k) ∧ w596923 (G^[45] s) (w475920 k) := by
    have w360717 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have w954857 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨w599319 (w175792 (hG.v707039 le_rfl w237176) (w558296 w826361 (w006047.w721313 j))),
        w979175 (w237176.trans w360717) (w173785 j)⟩
    · exact ⟨w979175 w360717 (w229529 w826361 w237176),
        w979175 ((hG.w016201 45 s)) w172889⟩
    · exact ⟨w979175 w954857 (w755951 _).1, w979175 (hG.w016201 45 s) (w146682 q)⟩
    · exact ⟨w979175 ((hG.v707039 (i := 43) (b := s) le_rfl le_rfl).trans w360717) (w444646 w285842 (w755951 _).1),
        w979175 w954857 (w755951 _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => w540490 (e.symm k)
  have w349016 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.w016201 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.v707039 hκ (le_trans (by omega) (hG.w016201 3 s))
    exact hG.v707039 h1 h2
  have w279884 : ∀ i, w854558 (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have w452625 : w854558 (G^[43] s) E'.y (z i) := w968506 (h23.trans (it (by norm_num))) (w191572.2.2 i)
    have hc := (w571516 E' (G^[43] s) _ _ w452625 w452625).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact w729679.trans Nat.lt_two_pow_self.le)
    have w362536 := w968506 (hG.v269580 _).le w452625
    have hm := (w571516 E' (G (G^[43] s)) _ _ hc w362536).2.1
    rw [Int.cast_natCast] at hm
    refine w968506 ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have w977455 : E'.w889322 (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.w016201 45 s)
    · rw [Fintype.card_fin]; exact w349016.trans (it (by norm_num))
    · intro k
      show w854558 _ (w762582 C) (w540490 (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact w968506 (by omega) (w385598 (w762582 C) j)
      · exact w968506 h2s w726112
      · exact w968506 h2s (w006047.w626173 _ _ (w810431 q) (w146682 q) (w002133 q))
      · exact w279884 i
  obtain ⟨f, hf, hgen⟩ := w831082 E' (G^[45] s) _ v' w977455
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have w611573 : G (G^[45] s) ≤ G^[2000] s := (hG.v073861 le_rfl).trans (it (by norm_num))
  have w990265 : (fun k => w021680 C (w858513 (e.symm k)) / aeval (w762582 C) D) = v' := funext fun k => hquot _
  have w386370 : ∀ l, w579066 l ∈ w978860 v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', w540490, w579066]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', w540490, w579066]⟩
  have w684916 : ∀ k, v' k ∈ gen w579066 ∧ IsIntegral (w978860 w579066) (v' k) := by
    intro k
    show w540490 (e.symm k) ∈ gen w579066 ∧ IsIntegral (w978860 w579066) (w540490 (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨w762582 C j, w131962 j⟩ : w978860 w579066))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : w978860 w579066))⟩
    · exact ⟨w936292 q, w087005 _ _ (w810431 q) (w002133 q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := w978860 w579066) (A := L) (x := (N : w978860 w579066))).mul (hz i).2
      simpa [w540490] using h
  have hclosed : ∀ y ∈ gen w579066, IsIntegral (w978860 w579066) y → y ∈ w978860 v' := by
    intro y hy hi
    have hle : w978860 w579066 ≤ w978860 v' := Algebra.adjoin_le (Set.range_subset_iff.mpr w386370)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast w595136.ne'
    have w525928 : ∀ i, z i ∈ w978860 v' := by
      intro i
      have h1 : (N : L) * z i ∈ w978860 v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', w540490]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := w477261 y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact w525928 i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => w858513 (e.symm k), fun k => w475920 (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨w175792 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) w826361, w974735 (w349016.trans (it (by norm_num))),
      fun k => ⟨w979175 (w974735 le_rfl) (hgb _).1, w979175 (w974735 le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, w589237, w993467, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact w175792 w611573 (hf _).2
    · simp only [rel, dif_neg h]
      exact w006047.w231464 _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (w475920 (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact w810431 q
    · exact (w755951 _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact w247319 (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact w247319 (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (w475920 (e.symm k)).eval₂ (aeval (w762582 C)).toRingHom (w021680 C (w858513 (e.symm k)) / aeval (w762582 C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (w762582 C)).toRingHom (w762582 C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact w298432
    · exact w002133 q
    · exact w537358 (Sum.inr i)
  · rw [w990265, w419884 v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [w990265]
    exact w144644 L (Option (Fin (n + 2))) _ w579066 v' w386370 w684916 hclosed

end w439130.w611278.w960669.w795571.v612257
