import P.M15399
import P.M26042
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem w911996.w603695 {ι : Type} (K : IntermediateField ℚ w687479) (P : MvPolynomial ι w687479)
    (y : ι → w687479) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem w911996.w648606 (S : w911996 w687479) (x : S.ι → w687479) : ∃ K : IntermediateField ℚ w687479, FiniteDimensional ℚ K ∧
    (∀ n i, S.v987712^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set w687479 := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set w687479)) ∪ ⋃ P ∈ s, (P.coeffs : Set w687479)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set w687479) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact w911996.w603695 _ _ _ (hF i) ih
theorem w911996.w796636 (S : w911996 w687479) (σ : w816080) (y : σ.I → S.ι → w687479) (w327984 : ∀ i, S.w662836 (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |v818239 (S.v987712 (y i)) - S.d * v818239 (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → w687479) : σ.Q)
  have w387558 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.w992459 (fun i => y i j)] with i hi
    funext j
    exact hi j
  have w579418 : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.w081756 a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have w408410 : S.w662836 Y := by
    intro P hP
    refine RingHom.mem_ker.2 (w579418 _ ?_)
    filter_upwards [σ.w529034 Y P, w387558] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (w327984 i hP)
  have w881920 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.v987712 Y j) i) = S.v987712 (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.w529034 Y (S.F j), w387558] with i hi hi'
    funext j
    rw [show S.v987712 Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.w081756 (Y j) 0 0 0)).and w387558).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have w573381 := fun (O : ValuationSubring σ.Q) (hO : Over w687479 O) => w911996.w358306 S w408410 O hO
  have hA : S.v987712 Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over w687479 (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ w874281 ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : w874281 ⊤ (S.v987712 Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(w573381 ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : w874281 ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.w634901 (S.v987712 Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (w573381 O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.w634901 Y (S.v987712 Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (w573381 O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, w387558, w881920] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem w911996.w828608 (S : w911996 w687479) : ∃ C : ℝ, ∀ y, S.w662836 y → |v818239 (S.v987712 y) - S.d * v818239 y| ≤ C := by
  set K₀ : ℝ := |v818239 (S.v987712 (0 : S.ι → w687479)) - S.d * v818239 (0 : S.ι → w687479)|
  by_contra w713276
  push Not at w713276
  choose y w327984 hy using fun n : ℕ => w713276 (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have w578772 : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := w911996.w796636 S ⟨ℕ, hyperfilter ℕ, fun n => n, w578772⟩ y w327984 hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (w578772.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem w911996.w483089 (S : w911996 w687479) : S.v987712 (0 : S.ι → w687479) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → w687479) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.w169362 i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem w911996.w308310 (S : w911996 w687479) {x} (hx : S.v527894 x) (n : ℕ) : S.v987712^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := w687479) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.w483089 j, eval_X, Pi.zero_apply]
theorem w911996.w243557 {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w911996.w830357 (S : w911996 w687479) (c : w687479) (y : S.ι → w687479) :
    S.v987712 (c • y) = c ^ S.d • S.v987712 y := by
  funext i
  simp only [w593071.v987712, Pi.smul_apply, smul_eq_mul]
  exact w911996.w243557 (S.w169362 i) c y

theorem w911996.w761662 (S : w911996 w687479) (c : w687479) (y : S.ι → w687479) (k : ℕ) :
    S.v987712^[k] (c • y) = c ^ S.d ^ k • S.v987712^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w911996.w830357, ih, pow_succ',
      pow_mul]

theorem w911996.w510102 (S : w911996 w687479) {z : S.ι → w687479} {p : ℕ} {t : w687479}
    (h : S.v987712^[p] z = t • z) (j : ℕ) : ∃ s : w687479, S.v987712^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, w911996.w761662, h, smul_smul]

theorem w911996.w654085 {n : ℕ} (hn : 1 < n) (w : Fin n → w687479) :
    ∃ Q : MvPolynomial (Fin n) w687479, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have w713276 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X w687479 i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [w713276] at this
    exact hw this

theorem w911996.w170084 (S : w911996 w687479) {x} (hx : S.v527894 x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : w687479) :
    S.v987712^[m] x ≠ c • S.v987712^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : w687479, 0 < p ∧ S.v987712^[p] (S.v987712^[a] x) = t • S.v987712^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.w308310 hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, w307765, w146387, hQz⟩ := w911996.w654085 hn fun i => S.v987712^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := w146387.rename_isHomogeneous
  have w903072 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => w307765 (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 w903072
  obtain ⟨s, hs⟩ := S.w510102 hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, w911996.w243557 hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem w911996.w944041 (S : w911996 w687479) {x : S.ι → w687479} (hx : S.w662836 x) (n : ℕ) :
    S.w662836 (S.v987712^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.v987712^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem w911996.w633211 {ι : Type} [Fintype ι] (K : v896959) (y : ℕ → ι → w687479)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, v818239 (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : w687479, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have w463900 : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := w466653 K (y' n)
    have h' : v818239 (fun i => ((y' n i : K.F) : w687479)) = v818239 (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (w463900 n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : w687479)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem w911996.w188184 (S : w911996 w687479) {x} (hx : S.v527894 x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ v818239 (S.v987712^[n] x) ∧ v818239 (S.v987712^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, w819175⟩ := S.w828608
  have hon := S.w944041 hx.1
  set h : ℕ → ℝ := fun n => v818239 (S.v987712^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact w819175 _ (hon n)
  have w775327 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg w775327 (by linarith)
  have w259668 : ((S.d : ℝ) - 1) * B = C0 := by
    have w110546 : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ w110546]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have w490760 : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) w490760, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n w815254 => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n w815254
        induction n, w815254 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have w462571 : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel w815254]
      have := low n w815254
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [w462571]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.w648606 x
    obtain ⟨m, n, hmn, c, hc⟩ := w911996.w633211 ⟨K, hKf⟩ (fun n => S.v987712^[n] x)
      (fun n i => hK n i) (fun n => S.w308310 hx n) B hN
    exact S.w170084 hx hn hmn c hc
theorem w911996.w564345 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have w424931 : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with w332491
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [w424931] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem w911996.w408401 (S : w911996 w687479) (x : S.ι → w687479) : ∃ C : ℝ, ∀ n j, v818239 ![1, S.v987712^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → w687479 := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := v896959.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => v896959.w551681 c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F w687479)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, v896959.w551681 c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose w582045 w379302 using hF
  have hom : ∀ i, (w582045 i).IsHomogeneous S.d := by
    intro i m hm
    apply S.w169362 i
    rw [← w379302 i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F w687479).injective).mpr hm
  obtain ⟨B, hB⟩ := w911996.w564345 S.two_le w582045 hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.v987712 (fun i => (y i : w687479)) =
      fun i => ((MvPolynomial.eval y (w582045 i) : K.F) : w687479) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← w379302 i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F w687479) (RingHom.id _) y (w582045 i)).symm
  have w453135 : ∀ n, S.v987712^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (w582045 i))^[n] z i : K.F) : w687479) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : w687479), S.v987712^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (w582045 i))^[n] z)) ∘ ![none, some j]) k : K.F) : w687479) := by
    rw [w453135]
    funext k
    fin_cases k <;> rfl
  rw [hw, w466653]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem w911996.w255925 (S : w911996 w687479) {D : Ideal S.R} (hD : S.v445937 D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, w592256⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent w687479 y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) w687479 →ₐ[w687479] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ w687479 S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg w687479 (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans w592256.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at w592256 hle
  norm_cast at w592256 hle
  omega

theorem w911996.w461662 (S : w911996 w687479) {D : Ideal S.R} (hD : S.v445937 D) (h : S.w767836 D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.w733139 := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.w700337 hT hD h
  obtain ⟨P, w883164, w903072⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.w255925 hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply w903072
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P w883164 m)

theorem w911996.w545214 (S : w911996 w687479) {x : S.ι → w687479} {D : Ideal S.R} (h : D ≤ w001567 w687479 x) (j : ℕ) :
    S.push^[j] D ≤ w001567 w687479 (S.v987712^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.w623717]
    exact Ideal.comap_mono ih

theorem w911996.w785971 (S : w911996 w687479) {x} (hx : S.v527894 x) {D} (hD : S.v445937 D) (h : S.w767836 D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → w687479) (P : S.R), (aeval y : S.R →ₐ[w687479] w687479) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ w001567 w687479 x := fun P hP => by
    rw [w001567, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.w445198 hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, w249795, w003901⟩ := S.w461662 hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg w249795
  rw [zero_add] at hj
  have hD' : D ≤ w001567 w687479 (S.v987712^[π * j] x) := by
    have w571671 := S.w545214 hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at w571671
  have w579418 := hD' w003901
  rw [w001567, RingHom.mem_ker, key] at w579418
  exact hj w579418

namespace w816080
variable (σ : w816080) {ι : Type} [Fintype ι]
def w059429 (S : w911996 w687479) (x : S.ι → w687479) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.v987712^[n i] x j : σ.I → w687479) : σ.Q)
def w478512 (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem w776197 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (S : w911996 w687479) {y : S.ι → Ω} (hy : S.w662836 y) :
    S.w662836 (S.v987712 y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [w001567, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [w001567, RingHom.mem_ker]
  exact h

theorem w480622 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (S : w911996 w687479) {y : S.ι → Ω} (hy : S.w662836 y)
    (m : ℕ) : S.w662836 (S.v987712^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact w776197 S ih

theorem w424701 (S : w911996 w687479) {x} (hx : S.w662836 x) (n : σ.I → ℕ) : S.w662836 (σ.w059429 S x n) := by
  intro P hP
  rw [w001567, RingHom.mem_ker]
  let φ : (σ.I → w687479) →ₐ[w687479] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.w059429 S x n = fun j => φ (fun i => S.v987712^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.v987712^[n i] x j) P = 0 := by
    funext i
    have h := w480622 S hx (n i) hP
    rw [w001567, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.v987712^[n i] x j) (Pi.evalAlgHom w687479 (fun _ => w687479) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem w039938 (S : w911996 w687479) (x) (n : σ.I → ℕ) : S.v987712 (σ.w059429 S x n) = σ.w059429 S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → w687479) (P : MvPolynomial S.ι w687479),
      aeval (fun k => ((f k : σ.I → w687479) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → w687479) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I w687479) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => w687479) i)
        (Pi.constRingHom σ.I w687479) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I w687479) f P).symm
  show aeval (fun k => ((fun i => S.v987712^[n i] x k : σ.I → w687479) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem w478512.v121055 {σ : w816080} {d : ℕ} {n : σ.I → ℕ} (h : σ.w478512 d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.w478512 d fun i => n i - u := by
  obtain ⟨c, C, hc, w000881⟩ := h
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have w513829 : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.w578772.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [w000881, w513829] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ w110546 hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [w000881, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem w532027 (S : w911996 w687479) (x) (n : σ.I → ℕ) (h : σ.w478512 S.d n) (j) : σ.v721114 (σ.w059429 S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.w648606 x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.w059429 S x n j) i = S.v987712^[n i] x j :=
    σ.w992459 fun i => S.v987712^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have w795580 := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at w795580
  · obtain ⟨C, hC⟩ := w137877 K
    refine le_antisymm ?_ bot_le
    rw [w444202, v999886]
    calc σ.w573097 (fun i => ENNReal.ofReal (w618774 (σ.rep (σ.w059429 S x n j) i)))
        ≤ σ.w573097 (fun _ => ENNReal.ofReal C) := σ.w721350 (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.w452297 ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, w513829⟩ := h
    obtain ⟨C, hC⟩ := S.w408401 x
    have w313712 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.w081756 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.w059429 S x n j] l) i) = ![1, S.v987712^[n i] x j] :=
      (w313712.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * v818239 (fun l => σ.rep (![1, σ.w059429 S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and w513829).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * v818239 ![1, S.v987712^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.v277031 hc.le (le_max_right C 0) hle
    rw [σ.w625267, mul_one] at hlim
    intro htop
    change σ.v054060 _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem w654189 (S : w911996 w687479) (x : S.ι → w687479) (n : σ.I → ℕ) :
    σ.w868153 (σ.w059429 S x n) = σ.v054060 fun i => v818239 (S.v987712^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.w059429 S x n j) i = S.v987712^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.w992459 (fun i => S.v987712^[n i] x j)
  unfold w868153 v054060
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.w059429 S x n j) i) = S.v987712^[n i] x from funext hi]
theorem w896241 (S : w911996 w687479) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → w687479, S.w662836 y →
    |v818239 (S.v987712^[u] y) - (S.d : ℝ) ^ u * v818239 y| ≤ B := by
  obtain ⟨C, hC⟩ := S.w828608
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.w662836 (S.v987712^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact w593071.w662836.v987712 hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |v818239 (S.v987712 (S.v987712^[u] y)) - (S.d : ℝ) ^ (u + 1) * v818239 y|
        = |(v818239 (S.v987712 (S.v987712^[u] y)) - S.d * v818239 (S.v987712^[u] y)) +
            S.d * (v818239 (S.v987712^[u] y) - (S.d : ℝ) ^ u * v818239 y)| := by ring_nf
      _ ≤ |v818239 (S.v987712 (S.v987712^[u] y)) - S.d * v818239 (S.v987712^[u] y)| +
            |(S.d : ℝ) * (v818239 (S.v987712^[u] y) - (S.d : ℝ) ^ u * v818239 y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem w609587 (S : w911996 w687479) {x} (hx : S.v527894 x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.w478512 S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ v818239 (S.v987712^[n i] x) ∧ v818239 (S.v987712^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, w772902⟩ := h
  obtain ⟨c', C', hc', w529958⟩ := S.w188184 hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 w529958
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (w478512.v121055 ⟨c, C, hc, w772902⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (w772902.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ v818239 (S.v987712^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc v818239 (S.v987712^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem w158658 (S : w911996 w687479) {x} (hx : S.v527894 x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.w478512 S.d n) :
    σ.w868153 (σ.w059429 S x n) ≠ 0 ∧ σ.w868153 (σ.w059429 S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.w868153 (σ.w059429 S x fun i => n i - u) = σ.w868153 (σ.w059429 S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.w609587 S hx hn n h
  rw [σ.w654189]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.v277031 (f := σ.J) (g := fun i => v818239 (S.v987712^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.w625267, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.v277031 (f := fun i => v818239 (S.v987712^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.w625267, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.w654189]
    obtain ⟨B, hB⟩ := w896241 S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.w662836 (S.v987712^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact w593071.w662836.v987712 hm
    have w000881 : ∀ᶠ i in σ.U, |v818239 (S.v987712^[n i] x) - (S.d : ℝ) ^ u * v818239 (S.v987712^[n i - u] x)| ≤ B :=
      (w478512.v121055 h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.v277031 (f := fun i => v818239 (S.v987712^[n i] x)) (g := fun i => v818239 (S.v987712^[n i - u] x))
      (C := B) zero_le_one hdu (w000881.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.v277031 (f := fun i => v818239 (S.v987712^[n i - u] x)) (g := fun i => v818239 (S.v987712^[n i] x))
      (C := B) hdu zero_le_one (w000881.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem w339337 (y : ι → w687479) :
    Module.finrank ℚ (v896959.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem w121897 (f : ι → σ.I → ℝ) (hf : ∀ j, σ.v054060 (f j) = 0) :
    (σ.v054060 fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.v054060 fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.v999886] using σ.w452297 (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.w278068 _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem w017567 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.w868153 a ≤ σ.w868153 b := by
  have key := σ.w159508 a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold w874281
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem w171330 (x : ι → σ.Q) (h : ∀ j, σ.w868153 ![1, x j] ≠ ⊤) :
    σ.w868153 (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.w868153 (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.w130340]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have w573381 : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.w048989 hz w573381]
      refine σ.w017567 (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem w429451 (x : ι → σ.Q) (h : ∀ j, σ.v721114 (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (v896959.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.v054060 fun i => ∑ j, w618774 (σ.rep (x j) i)) = 0 ∧
    (σ.v054060 fun i => Real.log |(NumberField.discr (v896959.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.w868153 x ≠ ⊤ := by
  have w092302 : (σ.v054060 fun i => ∑ j, w618774 (σ.rep (x j) i)) = 0 :=
    σ.w121897 (fun j i => w618774 (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (v896959.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (v896959.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((w339337 _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, w092302, ?_, ?_⟩
  · have key := σ.v277031 (f := fun i => Real.log |(NumberField.discr (v896959.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, w618774 (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := w155178 fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [w092302, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.w130340]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.w171330 x fun j => (h j).2.2)
        (σ.w017567 hx fun j => ⟨some j, rfl⟩)
theorem w576594 {x y z : w687479} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem w828781 {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem w459921 {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over w687479 O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.w868153 ![1, c] ≤ σ.w868153 ![1, a] + σ.w868153 ![1, b] := by
  have w713276 : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.w048989 (w713276 a) (w713276 b)]
  have key := σ.w159508 ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (w713276 c) 1 1 hg
    (fun O hO => by
      have w573381 : ∀ t : σ.Q, w874281 O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [w874281, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          w874281 O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, w573381]
      refine (h O hO).trans (w828781 ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem w535574 (c : w687479) : σ.v721114 (algebraMap w687479 σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap w687479 σ.Q c) i = c :=
    (σ.w081756 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.v277031 (f := fun i => w618774 (σ.rep (algebraMap w687479 σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := w618774 c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.v054060 (fun _ => (0 : ℝ)) = 0 := by
      rw [v999886]; exact σ.w452297 ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.w159508 ![1, algebraMap w687479 σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap w687479 σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [w874281, Fin.univ_succ, hc])
    rw [σ.w130340] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem w947082 {a b c : σ.Q} (ha : σ.v721114 a) (hb : σ.v721114 b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield w687479, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.w868153 ![1, c] ≤ σ.w868153 ![1, a] + σ.w868153 ![1, b]) : σ.v721114 c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, w877478, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (w576594 ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.v277031 (f := fun i => w618774 (σ.rep c i)) (g := fun i => w618774 (σ.rep a i) + w618774 (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := w631569 ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.w278068 _ _)
    unfold w444202 at hra w877478 ⊢
    rw [hra, w877478, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem v720589 : ∃ E : IntermediateField w687479 σ.Q, ∀ a, a ∈ E ↔ σ.v721114 a := by
  refine ⟨{ carrier := {a | σ.v721114 a}
            mul_mem' := fun {a b} ha hb => σ.w947082 ha hb
              ((σ.w081756 a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.w459921 one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.w535574 1
            add_mem' := fun {a b} ha hb => σ.w947082 ha hb
              ((σ.w081756 a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.w459921 one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.w535574 0
            algebraMap_mem' := σ.w535574
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.w535574 0
              refine σ.w947082 (b := a) ha ha
                ((σ.w081756 a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.w459921 h0 fun O _ => ?_)
              have w573381 : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ w573381, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem w325700 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    w874281 O ![1, a] ≤ w874281 O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := w874281 O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem w755905 (F : IntermediateField ℚ w687479) [FiniteDimensional ℚ F]
    {p : Polynomial w687479} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : w687479} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F w687479) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F w687479) = p := hq
  have w190203 : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have w255491 : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, w190203, w255491⟩
  have w795580 : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x w255491) w190203
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ w687479).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ w795580

theorem w102293 (s : Set σ.Q) (hs : ∀ b ∈ s, σ.v721114 b) {a : σ.Q} (ha : IsAlgebraic (adjoin w687479 s) a)
    (h : σ.w444202 a = 0) : σ.v721114 a := by
  obtain ⟨E, hE⟩ := σ.v720589
  have w036893 : adjoin w687479 s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin w687479 s) a).map (algebraMap (adjoin w687479 s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have w432456 : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have w639332 : ∀ n, χ.coeff n ∈ adjoin w687479 s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have w740289 : ∀ k : Fin (χ.natDegree + 1), σ.v721114 (χ.coeff k) := fun k => (hE _).1 (w036893 (w639332 k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.w429451 (fun k : Fin (χ.natDegree + 1) => χ.coeff k) w740289
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.w483560 χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at w432456
    filter_upwards [hP, hd, hPe a, σ.w081756 0 0 0 0] with i hPi hdi w429416 h0
    have w713276 : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (v896959.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (w755905
      (v896959.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F w713276 (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact v896959.w551681 (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← w429416.1, w432456]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.w159508 ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using w325700 O hm w432456
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem w098673 {D : ℕ} (K : IntermediateField ℚ w687479) [FiniteDimensional ℚ K]
    (c : ℕ → w687479) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : w687479}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, w322530⟩ := h0
  have w190203 : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : w687479)) this
    exact w322530 (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have w255491 : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have w446003 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', w446003]
  have w814094 : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, w190203, w255491⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x w190203 w255491
    exact (Polynomial.natDegree_le_natDegree this).trans w814094
  set L : IntermediateField ℚ w687479 := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have w457275 : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have w159613 := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at w159613
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := w159613
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem w714697 {D : ℕ} (K : IntermediateField ℚ w687479) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.w047238 a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → w687479) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → w687479) : σ.Q) = ((0 : σ.I → w687479) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → w687479) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → w687479) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i w285144 hli w429416
  refine w098673 K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => w285144 n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ w429416

end w816080

end
end w955610
