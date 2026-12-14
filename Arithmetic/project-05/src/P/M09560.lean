module
public import P.M66245
public import P.M08792
public import P.M01304
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial
open w439130.w966260.w930355 (w526300 w748342 w423254 w775602 w289370)
open w439130.V.w972680 (w419437 w403269 w134651)

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := w759716 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem w628012 {G : ℕ → ℕ} (hG : w767388 G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem w586498 {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : v992012 h P) : v992012 h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : w854558 h y x) : w854558 h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 hh hb, he⟩

private theorem w231464 {σ : Type} (h : ℕ) : v992012 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem w002415 {σ : Type} (h : ℕ) : v992012 h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [w775602]
    exact Nat.one_le_two_pow⟩

private theorem w480969 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 h P) :
    v992012 h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change w526300 (-P) ≤ 2 ^ h; rw [w423254]; exact hP.2⟩

private theorem w248387 {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 h P)
    (hQ : v992012 h' Q) : v992012 (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w524220 {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, v992012 h (b i)) : v992012 (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact w002415 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact w248387 (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem w266155 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 h P) (k : ℕ) :
    v992012 (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact w002415 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

private theorem w766518 {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    v992012 h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change w526300 (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, w289370]; exact Nat.one_le_two_pow⟩

private theorem w069882 {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : w596923 h a) : w596923 h' a :=
  ⟨ha.1.trans hh, fun k => w586498 hh (ha.2 k)⟩

private theorem w783976 {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem w365870 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, v992012 h (f i)) :
    w596923 h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [w783976]
  split_ifs
  exacts [hf _, w231464 h]

private theorem w659894 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, v992012 h (f i)) :
    w596923 h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (w365870 f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, w783976]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using w480969 (hf ⟨k, hlt⟩)
  · simpa using w002415 (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using w231464 (σ := σ) h

private theorem w387302 {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, w913216 h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      v992012 ((d + 1) * h) q ∧ (∀ j, v992012 ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ w814361 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have w728137 := w524220 Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at w728137
    exact w586498 (Nat.mul_le_mul_right _ (Nat.le_succ d)) w728137
  · refine w586498 ?_
      (w248387 (hα j) (w524220 (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => w814361 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem v093863 {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have w295639 := minpoly.monic hint
  have w713276 : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p w295639 w713276).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem w934832 {G : ℕ → ℕ} (hR : v074912.v801307 G) (E : w198150) {h j : ℕ} {θ : E.K}
    (hθ : w854558 h E.y θ) (hj : j ≤ h) : w854558 (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, w766518 () hj, w002415 h, by simp, by simp⟩

private theorem w722959 {G : ℕ → ℕ} (hR : v074912.v801307 G) (E : w198150) {σ : Type}
    (v : σ → E.K) {h : ℕ} (w573381 : ∀ i, w854558 h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : v992012 h q) :
    w854558 (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ w573381 ⟨q, 1, hq, w002415 h, by simp, by simp⟩

theorem w686574 : w050876 := by
  intro G G' hGG' w727006 g X τ γ ι _ _ _ y c w hS
  obtain ⟨w571516, w890316, -, -, w362630, w951566, -, -, -, -, -, w830589⟩ := w727006
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (w496146 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => w759716 hG k g
  have w424931 : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    w496146 hG hij le_rfl
  let E : w198150 := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have w144868 : ∀ i, w854558 g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have w299727 : ∀ h, g ≤ h → E.w889322 h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => w968506 hgh (w144868 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := w134651 X γ c hS.base
  obtain ⟨w741417, -, w823514, w208439, w059454, w822623⟩ := w830589 E g (γ ⊕ Fin X.s) ι v w (w299727 g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) w741417).natDegree = d := ⟨_, rfl⟩
  rw [hd] at w059454
  have w504095 : IsIntegral (gen v) w741417 := w208439.isIntegral
  have w497186 : IntermediateField.adjoin (gen v) {w741417} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {w741417}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {w741417})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact w822623 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := w059454.trans (w424931 (i := 1) g (by norm_num))
  have w238426 : ∀ j ≤ d, w854558 (G^[2] g) y (w741417 ^ j) := fun j hj =>
    w934832 w890316 E w823514 (hj.trans w059454)
  obtain ⟨a, ha, w554030⟩ := w951566 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => w741417 ^ (j : ℕ))
    (w741417 ^ d) (w299727 _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => w238426 j j.2.le⟩
    (w238426 d le_rfl) (v093863 w504095 w497186 hd.le _)
  have w863316 : ∀ j, w913216 (G^[4] g) v (a j) := fun j =>
    w362630 E (G^[3] g) _ v (a j) (w299727 _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, w684218, w456042⟩ := w387302 v a w863316
  have w299620 : d ≤ G^[4] g := hd₂.trans (w424931 g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (w628012 hG w299620).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (w628012 hG (w299620.trans (w424931 g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, w370961⟩ : ∃ ϑ, ϑ = aeval v q₀ * w741417 := ⟨_, rfl⟩
  obtain ⟨f, w388461⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, v992012 (G^[6] g) (f k) := fun k => by
    rw [w388461]
    refine w586498 ?_ (w248387 (hN k) (w266155 hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have w627810 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have w000035 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have w703229 : w596923 (G^[6] g) W :=
    hW ▸ w659894 f (w299620.trans ((w424931 g (by norm_num)))) hf
  have w432456 : w930919 c X.T ϑ W = 0 := by
    simp only [w930919, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, w370961, mul_pow, w554030, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [w388461, map_mul, map_pow, ← w456042 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (w403269 c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← w497186, IntermediateField.adjoin_simple_le_iff]
    have w384344 : w741417 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change w741417 = (aeval v q₀)⁻¹ * ϑ
      rw [w370961, ← mul_assoc, inv_mul_cancel₀ w684218, one_mul]
    rw [w384344]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have w795580 : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank w504095,
      htop, w497186]
  have w552961 : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [w000035, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), w795580]
  have w159613 : w972680.v896987 c X.T ϑ W := by
    intro p hp w247697 k
    have w618899 : p.map (w021680 c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, w403269 c X.T _⟩, rfl⟩
    obtain ⟨w066048, hpL⟩ := (Polynomial.mem_lifts _).1 w618899
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : w066048 = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have w118161 : Polynomial.aeval ϑ w066048 = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← w419437, w247697]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 w118161
      have h1 : w066048.degree ≤ p.degree := by
        rw [← Polynomial.degree_map w066048 (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq w552961)))
  have w197245 : w930919 c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro w197245
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero w627810 h, w419437,
          Polynomial.map_one, Polynomial.eval_one] at w432456
        exact one_ne_zero w432456
      · exact h
    have h := w159613 _ (Polynomial.degree_derivative_lt w627810.ne_zero) w197245 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, w627810.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have w105564 : w854558 (G^[7] g) y ϑ := by
    have hb : w854558 (G^[6] g) y (aeval v q₀) :=
      w722959 w890316 E v (fun i => w968506 (hgk 5) (w144868 i)) (w586498 h₅ hq₀)
    rw [w370961]
    exact (w571516 E (G^[6] g) _ _ hb (w968506 (w424931 (i := 1) g (by norm_num)) w823514)).2.1
  have w992116 : d ≤ G^[7] g := w299620.trans (w424931 g (by norm_num))
  have w462571 : ∀ j < d, w854558 (G^[8] g) y (ϑ ^ j) := fun j hj =>
    w934832 w890316 E w105564 (hj.le.trans w992116)
  refine ⟨ϑ, W, w968506 (hle 7 (by norm_num) g) w105564,
    w069882 (hle 6 (by norm_num) g) w703229, w627810, w432456, w197245, w159613, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => w496146 hG le_rfl hg'
  have w297743 : ∀ k, g' ≤ G^[k] g' := fun k => w759716 hG k g'
  have w331367 : d ≤ G^[8] g' := w992116.trans ((w424931 g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, w010337⟩ := w951566 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (w299727 _ (hg'.trans (w297743 8)))
    ⟨by change Fintype.card τ ≤ _; have := w297743 8; omega, by rw [Fintype.card_fin]; exact w331367,
      fun j => w968506 (hgg 8) (w462571 j j.2)⟩
    (w968506 (w297743 8) hx) (v093863 hint htop w795580.le x)
  have hquot : ∀ j, w913216 (G^[10] g') v (e j) := fun j =>
    w362630 E (G^[9] g') _ v (e j) (w299727 _ (hg'.trans (w297743 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', w076740, w318476⟩ := w387302 v e hquot
  have w249108 : d ≤ G^[10] g' := w331367.trans (w424931 g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (w628012 hG w249108).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    w586498 (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    w069882 (hle 11 (by norm_num) g')
      (w365870 N' (w249108.trans (w424931 g' (by norm_num))) fun k => w586498 h₁₁ (hN' k)),
    w076740, ?_⟩
  rw [w010337, Finset.mul_sum]
  simp only [w930919, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (w318476 k)

end w439130.V.w618655.Field
