import Mathlib
import P.M49818
import P.M05466
import P.M72770
import P.M95921
import P.M71648
import P.M15053
import P.M42878
import P.M41009
import P.M60442

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w026855

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

theorem w916985 (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (w563695 : z ≤ 10) (w635948 : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (w959414 : T' ≤ δ ^ 673) (w367541 w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (w009678 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    w632472 (bind₁ (w028712 w c1) (bind₁ (w028712 w367541 c2) (∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ))))
      (v821188 δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set w355795 : w028937 := ∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ) with w958934
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) w635948
      _ = δ ^ 674 := by rw [← pow_succ']
  have w921596 : w355795.totalDegree ≤ δ ^ 674 := (w304924 z D1 v).trans hD0
  have w306810 : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 w563695
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left w635948 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have w070485 : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have w895170 : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl w959414
        _ = δ ^ 736 := by rw [← pow_add]
    have w915672 : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have w905775 : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) w959414
        _ = δ ^ 674 := by rw [← pow_succ']
    have w383179 : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul w905775 (Nat.pow_le_pow_left w915672 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add w306810 w383179).trans (w451015 h2 (by norm_num) (by norm_num))
  set w894424 := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with w624218
  have hE : w894424 * (2 * δ ^ 1534 + w894424) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + w894424 ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this w070485).trans (w451015 h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul w070485 this
      _ = δ ^ 16091 := by rw [← pow_add]
  have w649318 : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (w894424 * (2 * δ ^ 1534 + w894424)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have w895711 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (w451015 h2 (by norm_num) (by norm_num))
  have w147580 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (w451015 h2 (by norm_num) (by norm_num))
  have w203289 : w061632 w355795 ≤ 2 ^ δ ^ 16092 :=
    (w873757 z D1 v _ w649318).trans (v274435 h2 (w921846 w306810) le_rfl (by norm_num) (by norm_num))
  have w392273 : w061632 (bind₁ (w028712 w367541 c2) w355795) ≤ 2 ^ δ ^ 16093 :=
    (w100897 w367541 c2 _ w009678 w355795).trans (v274435 h2 w203289 (w224864 h1 (w921846 w895711) w921596 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have w357358 : (bind₁ (w028712 w367541 c2) w355795).totalDegree ≤ δ ^ 674 := by
    rw [w556543 w367541 c2 _ w009678]; exact w921596
  refine ⟨?_, ?_⟩
  · rw [w556543 w c1 _ hc1]
    refine w357358.trans ?_
    unfold v821188; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (w100897 w c1 _ hc1 _).trans ((v274435 h2 w392273 (w224864 h1 (w921846 w147580) w357358
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold v821188; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem w625133 : w900958 := by
  intro F _ _ y q z δ K ξ lam mu m hK w750954 hS w hw c1 hc1 c N w728383 α β' hc w595136 w070265 w451192 w403388 w513159 w773064
    w128750 w932615 w970509 w675720 w470264 w526626 hbv w055743 w700477 w741564
  obtain ⟨w563695, hLP, w872485, w075152, w825956⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans w750954
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨w959414, hsum, -, w635948⟩ := v818318 δ K hδ hK1 w750954
  set b' := α * N.coeff 0 + β' * w728383.leadingCoeff with hb'
  have w475830 : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at w055743; exact lt_irrefl _ w055743
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : w515026 (z - 1) = ∅ := by ext i; simp [w515026]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at w055743; exact lt_irrefl _ w055743
  set w367541 : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have w825310 : w367541 < w := by rw [Fin.lt_def]; simp only [w367541]; omega
  have w893953 : b'.vars ⊆ v746011 w367541 := hbv.trans (by
    intro i; simp only [w515026, v746011, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, w367541]; omega)
  obtain ⟨c2, w067427, -, -, w762816⟩ := w792406 10 w367541 b' w475830 w893953 ℚ 1 0 (Or.inl one_ne_zero)
  have w009678 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (w067427 i).trans (by omega)
  set w649985 : w028937 →+* w028937 := (bind₁ (w381272 w367541 c2) : w028937 →ₐ[ℤ] w028937).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := w543874 δ with hμ
  set k := w728383.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (w513159 k le_rfl)
  have w755951 : ∀ n, (w728383.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (w513159 n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have w585435 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => w907469 _ (hLP.1 i).1
  have hbd' : ∀ p : w028937, (((bind₁ lam : w028937 →ₐ[ℤ] w028937) : w028937 →+* w028937) p).totalDegree ≤ p.totalDegree :=
    fun p => (w836432 _ _ p lam).2 w585435
  have hX1 : w689164 (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    w077221 (w611595 (w528744 (w915149 2) (w422852 _ hbd' (w759736 μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have w966046 : w689164 (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    w528744 (w915149 0) (w422852 _ hbd' (w859161 μ (T' + μ) c))
  have w493987 : w689164 N (δ ^ 14) 0 := fun n => by simpa using (w451192 n).2.1
  have w403652 := w777048 lam μ T' c N w728383 α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 w970509 w675720 w493987 w755951
  have w908909 := w777048 lam μ T' c N w728383 α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    w966046 w970509 w675720 w493987 w755951
  have hT := w935568 δ T' hδ w959414

  have w724023 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have w861065 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have w560602 : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have w357419 : ∀ i, w061632 (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have w201026 := w819269 δ T' c hδ w959414 hc lam w357419 N w728383 α β' w070265 (fun i => (w451192 i).2.2) hk w773064 w470264 w526626
  have hN := w371454 δ hδ N w070265 (fun i => (w451192 i).2.2)
  have w895711 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (w451015 h2 (by norm_num) (by norm_num))
  have w403346 : ∀ p : w028937, (w649985 p).totalDegree = p.totalDegree := fun p => w938581 w367541 c2 _ w009678 p
  have w887303 : ∀ p : w028937, w061632 (w649985 p) ≤ w061632 p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => w568523 w367541 c2 _ w009678 p
  have w791736 : ∀ j', w367541 < j' → ∀ H : w028937, w813283 j' H → w813283 j' (w649985 H) :=
    fun j' h H hH => w532396 w367541 c2 _ w009678 j' h H hH
  set base : Fin 10 → Polynomial w028937 := fun j =>
    if j = w367541 then w371478 lam μ T' c N w728383 α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial w028937 := fun j => (base j).map w649985 with w831082
  have w869464 : ∀ j : Fin 10, z - 2 ≤ j.val → j = w367541 ∨ j = w ∨ (z ≤ j.val ∧ j ≠ w367541 ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = w367541
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base w367541 = w371478 lam μ T' c N w728383 α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt w825310).symm]
  have hbo : ∀ j, j ≠ w367541 → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have w196288 : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have w221876 : (Rel w367541).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (w381272 w367541 c2) b' := by
    show (Polynomial.map w649985 (base w367541)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, w227483, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have w687556 : ∀ j : Fin 10, z - 2 ≤ j.val → w813283 j ((Rel j).coeff 0) := by
    intro j hj
    rcases w869464 j hj with h | h | ⟨w261566, a, b⟩
    · rw [h, w221876]; exact w217571 w367541 _ w196288 _ ⟨w762816, by rw [w938581 w367541 c2 _ w009678]; exact w055743⟩
    · rw [h]; show w813283 w ((Polynomial.map w649985 (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact w791736 w w825310 _ w595136
    · show w813283 j ((Polynomial.map w649985 (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact w791736 j (by rw [Fin.lt_def]; simp only [w367541]; omega) _ (w075152 j w261566).1
  have w914168 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have w560602 : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have w531508 : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have w795580 : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map w649985 (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases w869464 j hj with h | h | ⟨w261566, a, b⟩
    · rw [h, hb2, w403346]
      refine (w403652 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ w914168
    · rw [h, hbw, w403346]
      refine (w451192 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have w643537 : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, w061632 ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show w153357 (Polynomial.map w649985 (base j)) ≤ _
    rcases w869464 j hj with h | h | ⟨w261566, a, b⟩
    · rw [h, hb2]
      exact (w573275 w367541 c2 _ w009678 _ (δ ^ 720) (w077221 w908909 w861065 le_rfl)).trans
        (v274435 h2 w201026 (w224864 h1 (w921846 w895711) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (w573275 w367541 c2 _ w009678 _ (δ ^ 14) w493987).trans (w364622 h1 (v274435 (e := 315) h2 hN
        (w224864 h1 (w921846 w895711) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (w185874 _).trans ((w887303 (m j)).trans (w364622 h1 (v274435 (e := 65) h2 (w075152 j w261566).2.2
        (w224864 h1 (w921846 w895711) ((w075152 j w261566).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ w534134 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have w974735 : w534134 (n := 10) (z - 2) = insert w367541 (insert w (w534134 z)) := by
      ext j; simp only [w534134, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w367541, Fin.ext_iff]
      omega
    have hn1 : w367541 ∉ insert w (w534134 (n := 10) z) := by
      simp only [w534134, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w367541, Fin.ext_iff]; omega
    have hn2 : w ∉ w534134 (n := 10) z := by
      simp only [w534134, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [w974735, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel w367541).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [w221876, w920881 _ w196288, w938581 w367541 c2 _ w009678]; exact w700477
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map w649985 (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, w403346]; exact (w451192 0).2.1
    have hcard : (w534134 (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [w534134, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          w534134 (n := 10) z ⊆ w534134 (n := 10) 2)).trans (by decide)
    have w694113 : ∏ j ∈ w534134 (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have w261566 : z ≤ j.val := by simpa [w534134] using hj
      have a : j ≠ w367541 := fun h => by rw [h] at w261566; simp only [w367541] at w261566; omega
      have b : j ≠ w := fun h => by rw [h] at w261566; omega
      show ((Polynomial.map w649985 (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, w403346]; exact (w075152 j w261566).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 w694113)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have w725415 : T' * (∏ j ∈ w534134 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact w999912 δ K z _ hδ hK1 w750954 hz2 w563695 hρ
  obtain ⟨v, w961853, hvb, w325014, -, -, hcong⟩ := w709375 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (w031658 z D1 ι) (1 : ℤ)) w687556 w795580 (fun ι => w731310 z D1 ι)
    (fun ι => (w389494 _).trans Nat.one_le_two_pow) w643537 w725415

  beta_reduce at hcong
  set w355795 : w028937 := ∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ) with w958934
  refine ⟨T', 10 * D1, by omega, rfl, w959414, bind₁ (w028712 w367541 c2) w355795, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨w994948, w886568⟩ := Function.ne_iff.1 w961853
    have e := w758335 w367541 c2 _ w009678 w355795
    rw [h0, map_zero] at e
    have := w969738 z D1 w563695 v w994948
    rw [← w958934, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact w886568 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (w189504 w367541 c2 i).trans ?_)
    have hi' := w031171 z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [w515026, Finset.mem_filter, Finset.mem_univ, true_and, w367541]; omega
  · rw [w556543 w367541 c2 _ w009678]; exact w304924 z D1 v
  · exact w916985 δ z D1 T' hδ w563695 w635948 (by omega) w959414 w367541 w c1 c2 hc1 w009678 v hvb
  · intro p hp hR
    have w714772 : ∀ i, Core.w034681 p (ξ i) ≤ 1 := fun i => w529527 p _ (hp i)
    have w887064 : ∀ i, Core.w034681 p ((fun i => aeval ξ (w028712 w367541 c2 i)) i) ≤ 1 :=
      fun i => w387180 p ξ w714772 _
    have hxa : ∀ i, Core.w034681 p (w178212 y q i) ≤ 1 := fun i => by
      rw [← w872485 i]; exact w387180 p ξ w714772 _
    have ht : Core.w034681 p (q 0 - y 0) ≤ 1 := by rw [← w400072 y q]; exact w387180 p _ hxa _
    rw [aeval_bind₁]
    refine w966977 p _ w887064 _ ht T' w355795 Rel w325014 (w534134 (z - 2)) hcong ?_
    have w000881 : ∀ P : Polynomial w028937, ((P.map w649985).map (ev fun i => aeval ξ (w028712 w367541 c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, w785988 _ ξ (w381272 w367541 c2) (w265502 w367541 c2 _ w009678 ξ)]
    intro j hj
    show Core.w034681 p (((Polynomial.map w649985 (base j)).map _).eval _) ≤ _
    rw [w000881]
    have hpos : 0 ≤ Core.w034681 p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [w534134] using hj
    rcases w869464 j hj' with h | h | ⟨w261566, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, w741564]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.w034681 p (aeval ξ (m j)) ≤ _
      rw [(w825956 j w261566).1]; simpa using hpos

end
end w733392.X.w026855

namespace w733392.X

theorem w252486 : w733392.X.w900958 := w733392.X.w026855.w625133

end w733392.X
