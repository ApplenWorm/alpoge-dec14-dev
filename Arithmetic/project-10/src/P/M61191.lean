module
public import P.M91011

@[expose] public section

noncomputable section
namespace w439130.V.w159965
open Height AdmissibleAbsValues

variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem w667021 {ι : Type} (x : ι → K) (hx : x ≠ 0) :
    mulHeight x = (archAbsVal.map fun v => ⨆ i, v (x i)).prod *
      ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, (v : AbsoluteValue K ℝ) (x i) := by
  exact mulHeight_eq hx

omit [AdmissibleAbsValues K] in
theorem w233863 {ι : Type} [Finite ι] (v : AbsoluteValue K ℝ) (x : ι → K) (i : ι) :
    v (x i) ≤ ⨆ i, v (x i) :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

omit [AdmissibleAbsValues K] in
theorem w586769 {ι : Type} (v : AbsoluteValue K ℝ) (x : ι → K) : 0 ≤ ⨆ i, v (x i) :=
  Real.iSup_nonneg fun _ => v.nonneg _

theorem w361974 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : nonarchAbsVal (K := K) => ⨆ i, (v : AbsoluteValue K ℝ) (x i)).Finite := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have : Nonempty ι := ⟨i₀⟩
  refine (Set.Finite.biUnion (Set.toFinite {i | x i ≠ 0}) fun i (hi : x i ≠ 0) =>
    (hasFiniteMulSupport (K := K) hi : (Function.mulSupport fun v : nonarchAbsVal (K := K) =>
      (v : AbsoluteValue K ℝ) (x i)).Finite)).subset ?_
  intro v w573381
  simp only [Function.mem_mulSupport] at w573381
  simp only [Set.mem_iUnion, Function.mem_mulSupport, Set.mem_ofPred_eq]
  by_contra w264725
  push Not at w264725
  apply w573381
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hxi : x i = 0
    · simp [hxi]
    · exact (w264725 i hxi).le
  · calc (1 : ℝ) = (v : AbsoluteValue K ℝ) (x i₀) := (w264725 i₀ hi₀).symm
      _ ≤ _ := w233863 _ x i₀

theorem v285298 {J : Type} (s : Finset J) (f : J → ℝ) (h : ∀ j ∈ s, 1 ≤ f j) :
    1 ≤ ∏ j ∈ s, f j := by
  calc (1 : ℝ) = ∏ _j ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem w847575 {α J : Type} [Fintype J] (s : Multiset α) (c : ℝ) (U : α → ℝ)
    (Y : J → α → ℝ) (e : J → ℕ) :
    (s.map fun a => c * (U a * ∏ j, Y j a ^ e j)).prod =
      c ^ Multiset.card s * ((s.map U).prod * ∏ j, (s.map (Y j)).prod ^ e j) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ, mul_pow,
      Finset.prod_mul_distrib]
    ring

theorem w295782 {ι μ J κ : Type} [Fintype ι] [Fintype μ] [Fintype J] [Fintype κ]
    (x : ι → K) (u : μ → K) (hu : u ≠ 0) (y : J → κ → K) (hy : ∀ j, y j ≠ 0) (e : J → ℕ) {c : ℝ}
    (hc : 1 ≤ c)
    (w075085 : ∀ v ∈ archAbsVal (K := K),
      (⨆ i, v (x i)) ≤ c * ((⨆ k, v (u k)) * ∏ j, (⨆ k, v (y j k)) ^ e j))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i, v (x i)) ≤ (⨆ k, v (u k)) * ∏ j, (⨆ k, v (y j k)) ^ e j) :
    mulHeight x ≤ c ^ Multiset.card (archAbsVal (K := K)) * (mulHeight u * ∏ j, mulHeight (y j) ^ e j) := by
  classical
  by_cases hx : x = 0
  · rw [hx, mulHeight_zero]
    have h1 : 1 ≤ ∏ j, mulHeight (y j) ^ e j :=
      v285298 _ _ fun j _ => one_le_pow₀ (one_le_mulHeight _)
    have h2 : 1 ≤ mulHeight u * ∏ j, mulHeight (y j) ^ e j := one_le_mul_of_one_le_of_one_le (one_le_mulHeight _) h1
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) h2
  rw [w667021 x hx, w667021 u hu]
  simp_rw [w667021 _ (hy _)]
  have hA : (archAbsVal.map fun v => ⨆ i, v (x i)).prod ≤
      c ^ Multiset.card (archAbsVal (K := K)) * ((archAbsVal.map fun v => ⨆ k, v (u k)).prod *
        ∏ j, (archAbsVal.map fun v => ⨆ k, v (y j k)).prod ^ e j) := by
    rw [← w847575]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => w586769 v x) w075085
  have w605166 := w361974 hx
  have fU := w361974 hu
  have w387513 := fun j => w361974 (hy j)
  let S : Finset (nonarchAbsVal (K := K)) :=
    w605166.toFinset ∪ fU.toFinset ∪ Finset.univ.biUnion fun j => (w387513 j).toFinset
  have w659517 : (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, (v : AbsoluteValue K ℝ) (x i)) =
      ∏ v ∈ S, ⨆ i, (v : AbsoluteValue K ℝ) (x i) :=
    finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => by simp [S, w573381]
  have w094317 : (∏ᶠ v : nonarchAbsVal (K := K), ⨆ k, (v : AbsoluteValue K ℝ) (u k)) =
      ∏ v ∈ S, ⨆ k, (v : AbsoluteValue K ℝ) (u k) :=
    finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => by simp [S, w573381]
  have w679729 : ∀ j, (∏ᶠ v : nonarchAbsVal (K := K), ⨆ k, (v : AbsoluteValue K ℝ) (y j k)) =
      ∏ v ∈ S, ⨆ k, (v : AbsoluteValue K ℝ) (y j k) := fun j =>
    finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => by
      simp only [S, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.Finite.coe_toFinset,
        Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      exact Or.inr ⟨j, w573381⟩
  rw [w659517, w094317]
  simp only [w679729]
  have hN : ∏ v ∈ S, ⨆ i, (v : AbsoluteValue K ℝ) (x i) ≤
      (∏ v ∈ S, ⨆ k, (v : AbsoluteValue K ℝ) (u k)) *
        ∏ j, (∏ v ∈ S, ⨆ k, (v : AbsoluteValue K ℝ) (y j k)) ^ e j := by
    calc ∏ v ∈ S, ⨆ i, (v : AbsoluteValue K ℝ) (x i)
        ≤ ∏ v ∈ S, ((⨆ k, (v : AbsoluteValue K ℝ) (u k)) *
            ∏ j, (⨆ k, (v : AbsoluteValue K ℝ) (y j k)) ^ e j) :=
          Finset.prod_le_prod₀ (fun v _ => w586769 _ x) fun v _ => hnon v v.2
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_comm]
          simp only [Finset.prod_pow]
  have w595136 : 0 ≤ ∏ v ∈ S, ⨆ i, (v : AbsoluteValue K ℝ) (x i) :=
    Finset.prod_nonneg fun v _ => w586769 _ x
  have w985669 : 0 ≤ (archAbsVal.map fun v => ⨆ i, v (x i)).prod :=
    Multiset.prod_nonneg fun a ha => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 ha
      exact w586769 v x
  refine (mul_le_mul hA hN w595136 (w985669.trans hA)).trans_eq ?_
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem w961442 {ι μ J κ : Type} [Fintype ι] [Fintype μ] [Fintype J] [Fintype κ]
    (x : ι → K) (u : μ → K) (hu : u ≠ 0) (y : J → κ → K) (hy : ∀ j, y j ≠ 0) (e : J → ℕ) {c : ℝ}
    (hc : 1 ≤ c)
    (w075085 : ∀ v ∈ archAbsVal (K := K),
      (⨆ i, v (x i)) ≤ c * ((⨆ k, v (u k)) * ∏ j, (⨆ k, v (y j k)) ^ e j))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i, v (x i)) ≤ (⨆ k, v (u k)) * ∏ j, (⨆ k, v (y j k)) ^ e j) :
    logHeight x ≤ Multiset.card (archAbsVal (K := K)) * Real.log c +
      (logHeight u + ∑ j, e j * logHeight (y j)) := by
  have h := w295782 x u hu y hy e hc w075085 hnon
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hpos : ∀ j, 0 < mulHeight (y j) ^ e j := fun j => pow_pos (zero_lt_one.trans_le (one_le_mulHeight _)) _
  have hu0 : 0 < mulHeight u := zero_lt_one.trans_le (one_le_mulHeight _)
  unfold logHeight
  calc Real.log (mulHeight x)
      ≤ Real.log (c ^ Multiset.card (archAbsVal (K := K)) * (mulHeight u * ∏ j, mulHeight (y j) ^ e j)) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight _)) h
    _ = _ := by
        rw [Real.log_mul (pow_pos hc0 _).ne' (mul_pos hu0 (Finset.prod_pos fun j _ => hpos j)).ne',
          Real.log_mul hu0.ne' (Finset.prod_pos fun j _ => hpos j).ne', Real.log_pow,
          Real.log_prod fun j _ => (hpos j).ne']
        simp only [Real.log_pow]

omit [AdmissibleAbsValues K] in
theorem w309501 {ι : Type} (v : AbsoluteValue K ℝ) (s : Finset ι) (g : ι → K) {B : ℝ}
    (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ s.card * B :=
  (v.sum_le s g).trans ((Finset.sum_le_sum h).trans (by simp))

omit [AdmissibleAbsValues K] in
theorem w795075 {ι : Type} (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [AdmissibleAbsValues K] in
theorem w725939 {L : ℕ} (v : AbsoluteValue K ℝ) (b : Fin (L + 1) → K) (hb : b (Fin.last L) = 1) (y : K)
    (hy : ∑ l, b l * y ^ (l : ℕ) = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ (g : Fin L → K) (B : ℝ), 0 ≤ B → (∀ l, v (g l) ≤ B) → v (∑ l, g l) ≤ c * B) :
    (⨆ i, v (![y, 1] i)) ≤ c * ⨆ l, v (b l) := by
  set M := ⨆ l, v (b l) with w357003
  have hM : 1 ≤ M := by
    calc (1 : ℝ) = v (b (Fin.last L)) := by rw [hb, map_one]
      _ ≤ M := w233863 v b _
  have hcM : 1 ≤ c * M := one_le_mul_of_one_le_of_one_le hc hM
  refine ciSup_le fun i => ?_
  fin_cases i
  · show v y ≤ c * M
    by_cases hy1 : v y ≤ 1
    · exact hy1.trans hcM
    push Not at hy1
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have h0 : b (Fin.last 0) = 0 := by simpa using hy
      rw [hb] at h0
      exact absurd h0 one_ne_zero
    rw [Fin.sum_univ_castSucc, Fin.val_last, hb, one_mul] at hy
    have hyL : y ^ L = -∑ l : Fin L, b (Fin.castSucc l) * y ^ ((Fin.castSucc l : Fin (L + 1)) : ℕ) :=
      eq_neg_of_add_eq_zero_right hy
    have hr0 : 0 < v y ^ (L - 1) := pow_pos (zero_lt_one.trans hy1) _
    have hbound : v y ^ L ≤ c * (M * v y ^ (L - 1)) := by
      rw [← map_pow, hyL, map_neg_eq_map]
      refine hsum _ _ (mul_nonneg (zero_le_one.trans hM) hr0.le) fun l => ?_
      rw [map_mul, map_pow, Fin.val_castSucc]
      exact mul_le_mul (w233863 v b _) (pow_le_pow_right₀ hy1.le (by omega)) (by positivity)
        (zero_le_one.trans hM)
    have hsplit : v y ^ L = v y * v y ^ (L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hsplit, ← mul_assoc] at hbound
    exact le_of_mul_le_mul_right hbound hr0
  · show v 1 ≤ c * M
    rw [map_one]
    exact hcM

theorem w043190 {L : ℕ} (a : Fin (L + 1) → K) (ha : a (Fin.last L) ≠ 0) (y : K)
    (hy : ∑ l, a l * y ^ (l : ℕ) = 0) :
    logHeight₁ y ≤ Multiset.card (archAbsVal (K := K)) * Real.log (L + 1) + logHeight a := by
  set b : Fin (L + 1) → K := (a (Fin.last L))⁻¹ • a with w860044
  have hb : b (Fin.last L) = 1 := by simp [b, ha]
  have hby : ∑ l, b l * y ^ (l : ℕ) = 0 := by
    simp only [b, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hy, mul_zero]
  have w055743 : b ≠ 0 := fun h => by simp [h] at hb
  rw [← logHeight_smul_eq_logHeight a (inv_ne_zero ha), logHeight₁_eq_logHeight, ← w860044]
  have hL : (1 : ℝ) ≤ L + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have := w961442 (J := Empty) (κ := Empty) ![y, 1] b w055743 (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) hL
    (fun v _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      refine w725939 v b hb y hby hL fun g B hB hg => ?_
      refine (w309501 v Finset.univ g fun l _ => hg l).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      nlinarith)
    (fun v w573381 => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have h := w725939 v b hb y hby le_rfl fun g B hB hg => by
        rw [one_mul]
        exact w795075 v (isNonarchimedean v w573381) Finset.univ g hB fun l _ => hg l
      simpa using h)
  simpa using this

theorem w244254 {n : ℕ} (z : Fin n → K) (j : Fin n) :
    logHeight₁ (z j) ≤ logHeight (Fin.cons 1 z : Fin (n + 1) → K) := by
  have hz : (Fin.cons 1 z : Fin (n + 1) → K) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  rw [logHeight₁_eq_logHeight]
  have hloc : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (![z j, 1] i)) ≤ ⨆ k, v ((Fin.cons 1 z : Fin (n + 1) → K) k) := by
    intro v
    refine ciSup_le fun i => ?_
    fin_cases i
    · exact w233863 v (Fin.cons 1 z : Fin (n + 1) → K) j.succ
    · simpa using w233863 v (Fin.cons 1 z : Fin (n + 1) → K) 0
  have := w961442 (J := Empty) (κ := Empty) ![z j, 1] (Fin.cons 1 z : Fin (n + 1) → K) hz
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) le_rfl
    (fun v _ => by simpa using hloc v) (fun v _ => by simpa using hloc v)
  simpa using this

theorem w318108 : mulHeight (fun _ : Unit => (1 : K)) = 1 := by
  rw [w667021 _ (fun h => one_ne_zero (congrFun h ()))]
  simp

theorem w243799 {M : ℕ} (x : Fin (M + 1) → K) :
    logHeight x ≤ ∑ b, logHeight₁ (x b) := by
  have hu : (fun _ : Unit => (1 : K)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hy : ∀ b, (![x b, 1] : Fin 2 → K) ≠ 0 := fun b h => by
    have := congrFun h 1
    simp at this
  have hloc : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) ≤
      (⨆ _k : Unit, v 1) * ∏ b, (⨆ k, v (![x b, 1] k)) ^ 1 := by
    intro v
    simp only [map_one, ciSup_const, pow_one, one_mul]
    have h1 : ∀ b, 1 ≤ ⨆ k, v (![x b, 1] k) := fun b => by
      simpa using w233863 v ![x b, 1] 1
    refine ciSup_le fun b => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    calc v (x b) = v (x b) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (by simpa using w233863 v ![x b, 1] 0)
          (v285298 _ _ fun b' _ => h1 b') zero_le_one (zero_le_one.trans (h1 b))
  have := w961442 x (fun _ : Unit => (1 : K)) hu (fun b => ![x b, 1]) hy (fun _ => 1) le_rfl
    (fun v _ => by simpa using hloc v) (fun v _ => hloc v)
  have hu1 : logHeight (fun _ : Unit => (1 : K)) = 0 := by rw [logHeight, w318108, Real.log_one]
  simpa [hu1, logHeight₁_eq_logHeight] using this

theorem w567001 [CharZero K] {n L : ℕ} (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ) :
    ∃ (e : ℕ) (C : ℝ), ∀ z : Fin n → K,
      logHeight (fun l => MvPolynomial.aeval z (Q l)) ≤ e * logHeight (Fin.cons 1 z : Fin (n + 1) → K) + C := by
  classical
  let D : Finset (Fin n →₀ ℕ) := Finset.univ.biUnion fun l => (Q l).support
  let e : ℕ := ∑ d ∈ D, ∑ i ∈ d.support, d i
  let cf : Option (Fin (L + 1) × D) → K := fun o => o.elim 1 fun p => algebraMap ℚ K ((Q p.1).coeff p.2)
  have hcf : cf ≠ 0 := fun h => one_ne_zero (congrFun h none)
  refine ⟨e, Multiset.card (archAbsVal (K := K)) * Real.log (D.card + 1) + logHeight cf, fun z => ?_⟩
  have hz : (Fin.cons 1 z : Fin (n + 1) → K) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have hloc : ∀ (v : AbsoluteValue K ℝ) (c : ℝ),
      (∀ (l : Fin (L + 1)) (B : ℝ), 0 ≤ B →
        (∀ d ∈ (Q l).support, v (algebraMap ℚ K ((Q l).coeff d) * ∏ i ∈ d.support, z i ^ d i) ≤ B) →
          v (∑ d ∈ (Q l).support, algebraMap ℚ K ((Q l).coeff d) * ∏ i ∈ d.support, z i ^ d i) ≤ c * B) →
      (⨆ l, v (MvPolynomial.aeval z (Q l))) ≤
        c * ((⨆ k, v (cf k)) * ∏ _j : Unit, (⨆ k, v ((Fin.cons 1 z : Fin (n + 1) → K) k)) ^ e) := by
    intro v c hsum
    have w229801 : 1 ≤ ⨆ k, v ((Fin.cons 1 z : Fin (n + 1) → K) k) := by
      simpa using w233863 v (Fin.cons 1 z : Fin (n + 1) → K) 0
    have w406952 : 0 ≤ ⨆ k, v (cf k) := w586769 v cf
    simp only [Finset.univ_unique, Finset.prod_singleton]
    refine ciSup_le fun l => ?_
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine hsum l _ (mul_nonneg w406952 (pow_nonneg (zero_le_one.trans w229801) _)) fun d hd => ?_
    have w811978 : d ∈ D := Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hd⟩
    rw [map_mul, map_prod]
    refine mul_le_mul (w233863 v cf (some (l, ⟨d, w811978⟩))) ?_ (Finset.prod_nonneg fun i _ => v.nonneg _) w406952
    calc ∏ i ∈ d.support, v (z i ^ d i)
        ≤ ∏ i ∈ d.support, (⨆ k, v ((Fin.cons 1 z : Fin (n + 1) → K) k)) ^ d i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => by
            rw [map_pow]
            exact pow_le_pow_left₀ (v.nonneg _)
              (by simpa using w233863 v (Fin.cons 1 z : Fin (n + 1) → K) i.succ) _
      _ = (⨆ k, v ((Fin.cons 1 z : Fin (n + 1) → K) k)) ^ ∑ i ∈ d.support, d i :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ w229801
          (Finset.single_le_sum (f := fun d : Fin n →₀ ℕ => ∑ i ∈ d.support, d i)
            (fun _ _ => Nat.zero_le _) w811978)
  have hc : (1 : ℝ) ≤ D.card + 1 := by linarith [(Nat.cast_nonneg D.card : (0 : ℝ) ≤ D.card)]
  have := w961442 (J := Unit) (fun l => MvPolynomial.aeval z (Q l)) cf hcf
    (fun _ => (Fin.cons 1 z : Fin (n + 1) → K)) (fun _ => hz) (fun _ => e) hc
    (fun v _ => hloc v _ fun l B hB h => by
      refine (w309501 v _ _ h).trans (mul_le_mul_of_nonneg_right ?_ hB)
      have : (Q l).support.card ≤ D.card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem (fun l => (Q l).support) (Finset.mem_univ l))
      have : ((Q l).support.card : ℝ) ≤ D.card := by exact_mod_cast this
      linarith)
    (fun v w573381 => by
      simpa using hloc v 1 fun l B hB h => by
        rw [one_mul]
        exact w795075 v (isNonarchimedean v w573381) _ _ hB h)
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  linarith

end w439130.V.w159965
