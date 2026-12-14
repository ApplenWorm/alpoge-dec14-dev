module
public import P.M34581
public import P.M74343
public import P.M94072

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
namespace w015560
open MvPolynomial NumberField Height w439130.V.w618655 w351061

theorem w176238 {ι σ : Type} (s : Finset ι) (f : ι → σ →₀ ℕ) (hf : Set.InjOn f s) (c : ι → ℤ)
    {i : ι} (hi : i ∈ s) : (∑ j ∈ s, monomial (f j) (c j)).coeff (f i) = c i := by
  classical
  rw [coeff_sum, Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j hj hji
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (hf hj hi h) hji
  · exact fun h => absurd hi h

theorem w971836 {ι σ : Type} (s : Finset ι) (f : ι → σ →₀ ℕ) (hf : Set.InjOn f s)
    (c : ι → ℤ) : ∑ e ∈ (∑ j ∈ s, monomial (f j) (c j)).support, ((∑ j ∈ s, monomial (f j) (c j)).coeff e).natAbs ≤
      ∑ j ∈ s, (c j).natAbs := by
  classical
  have hsub : (∑ j ∈ s, monomial (f j) (c j)).support ⊆ s.image f := by
    intro e he
    obtain ⟨j, hj, w977828⟩ := Finset.mem_biUnion.1 (support_sum he)
    rw [Finset.mem_singleton.1 (support_monomial_subset w977828)]
    exact Finset.mem_image_of_mem f hj
  calc _ ≤ ∑ e ∈ s.image f, ((∑ j ∈ s, monomial (f j) (c j)).coeff e).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = ∑ j ∈ s, ((∑ j ∈ s, monomial (f j) (c j)).coeff (f j)).natAbs := Finset.sum_image hf
    _ = ∑ j ∈ s, (c j).natAbs := Finset.sum_congr rfl fun j hj => by rw [w176238 s f hf c hj]

def w650267 {m : ℕ} (D : ℕ) (P : MvPolynomial (Fin m) ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  ∑ d ∈ P.support, monomial (Finsupp.cons (D - d.degree) d) (P.coeff d)

theorem w701071 {m : ℕ} (D : ℕ) (s : Set (Fin m →₀ ℕ)) :
    Set.InjOn (fun d : Fin m →₀ ℕ => Finsupp.cons (D - d.degree) d) s := by
  intro d _ d' _ h
  simpa only [Finsupp.tail_cons] using congrArg Finsupp.tail h

theorem w648566 {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {d : Fin m →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := by
  exact le_totalDegree hd

theorem w566088 {m D : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P.totalDegree ≤ D) :
    (w650267 D P).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ ?_
  have h := w648566 hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
  simp only [Finsupp.cons_succ]
  rw [← Finsupp.degree_eq_sum]
  omega

theorem w458784 {m D : ℕ} (P : MvPolynomial (Fin m) ℤ) {d : Fin m →₀ ℕ} (hd : d ∈ P.support) :
    (w650267 D P).coeff (Finsupp.cons (D - d.degree) d) = P.coeff d :=
  w176238 P.support (fun d => Finsupp.cons (D - d.degree) d) (w701071 D _) P.coeff hd

theorem w642091 {m D : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) : w650267 D P ≠ 0 := by
  obtain ⟨d, hd⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP)
  intro h
  have hc := w458784 (D := D) P hd
  exact mem_support_iff.1 hd (by rw [← hc, h]; simp)

theorem w999347 {m e : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : v992012 e P) :
    v992012 e (w650267 e P) :=
  ⟨(w566088 hP.1).totalDegree_le,
    (w971836 P.support _ (w701071 e _) P.coeff).trans hP.2⟩

theorem w369152 {m D : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ) :
    aeval (Fin.cons 1 x : Fin (m + 1) → ℚ) (w650267 D P) = aeval x P := by
  conv_rhs => rw [P.as_sum]
  rw [w650267, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_succ]
  simp [Finsupp.cons_succ]

theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) : v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 1 ≤ G b :=
  calc b + 1 ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (w424165 hG b)) h b

theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w496146 hL.1 hi b).trans (hL.2 b)

theorem w300002 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (g : ℝ) * Real.exp (G (g + 1)) ≤ G' g := by
  set c := G (g + 1)
  have w783857 : g ≤ c := (Nat.le_succ g).trans ((Nat.le_succ _).trans (w424165 hL.1 (g + 1)))
  have hc : c ≤ G (G g) := hL.1.1 (w424165 hL.1 g)
  have w083233 : g * 3 ^ c ≤ G' g := by
    calc g * 3 ^ c ≤ (c + 2) ^ 2 * (c + 2) ^ c := by
          apply Nat.mul_le_mul
          · nlinarith
          · exact Nat.pow_le_pow_left (by have := w424165 hL.1 (g + 1); omega) c
      _ = (c + 2) ^ (c + 2) := by ring
      _ ≤ G c := hL.1.2 c
      _ ≤ G (G (G g)) := hL.1.1 hc
      _ = G^[3] g := rfl
      _ ≤ G' g := w659456 hL (by norm_num) g
  calc (g : ℝ) * Real.exp c ≤ g * 3 ^ c := by
        gcongr
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le c
    _ ≤ G' g := by exact_mod_cast w083233


theorem w998492 {m : ℕ} (a : Fin (m + 2) → ℤ) (ha : ∀ j, a j ≠ 0) (S : Set (FinitePlace ℚ))
    (hS : ∀ w ∈ S, ∃ j, w (a j : ℚ) ≠ 1) :
    ∑ᶠ w ∈ S, w874488.w370835 w ≤ Real.log (w856042 (∏ j, a j).natAbs) := by
  obtain ⟨e, he⟩ := w439130.V.w564828.v786994.w745143
  set f : FinitePlace ℚ → ℕ := fun w => (e w : ℕ)
  have w728137 : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hsub : f '' S ⊆ ((∏ j, a j).natAbs.primeFactors : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := hS w hw
    have := Fact.mk (e w).2
    have hdvd : ((f w : ℕ) : ℤ) ∣ a j := by
      by_contra hnd
      apply hj
      have h1 := (padicNorm.int_eq_one_iff (p := (e w : ℕ)) (a j)).2 hnd
      rw [(he w).2, w439130.V.w564828.w440787]
      simp [h1]
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨(e w).2, Int.natCast_dvd.1 (hdvd.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ j))),
      Int.natAbs_ne_zero.2 w728137⟩
  have hinj : Set.InjOn f S := fun w _ w' _ h => e.injective (Subtype.ext h)
  have hfin : (f '' S).Finite := (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ w ∈ S, w874488.w370835 w = ∑ᶠ w ∈ S, Real.log (f w : ℝ) :=
        finsum_mem_congr rfl fun w _ => by rw [w874488.w370835, (he w).1]
    _ = ∑ᶠ p ∈ f '' S, Real.log (p : ℝ) := (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (w856042 (∏ j, a j).natAbs : ℝ) := by
        rw [w856042, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem w378178 {m : ℕ} (a : Fin (m + 2) → ℤ) (hsum : ∑ i, a i = 0) (hgcd : Finset.univ.gcd a = 1) :
    Finset.univ.gcd (Fin.init a) = 1 := by
  have hlast : a (Fin.last (m + 1)) = -∑ j, Fin.init a j := by
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.init]
    linarith
  have hd : Finset.univ.gcd (Fin.init a) ∣ Finset.univ.gcd a := Finset.dvd_gcd fun j _ => by
    induction j using Fin.lastCases with
    | last =>
      rw [hlast]
      exact dvd_neg.2 (Finset.dvd_sum fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    | cast j => exact Finset.gcd_dvd (f := Fin.init a) (Finset.mem_univ j)
  rw [hgcd] at hd
  refine Int.eq_one_of_dvd_one ?_ hd
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

end w015560

open w015560 MvPolynomial NumberField Height w439130.V.w618655 w351061 in
theorem w534922 : w872573 := by
  intro G G' hL hT g n hn a hsum hgcd
  have w633919 : G g ≤ G' g := w659456 hL (i := 1) (by norm_num) g
  have hg1 : g + 1 ≤ G' g := (w424165 hL.1 g).trans w633919
  rcases n with _ | m
  · right
    intro i
    have hi : a i = 0 := by
      rw [Fin.sum_univ_one] at hsum
      rwa [Fin.fin_one_eq_zero i]
    rw [hi, Int.cast_zero, abs_zero]
    positivity
  by_cases h0 : ∃ j : Fin (m + 1), a j.castSucc = 0
  · obtain ⟨j, hj⟩ := h0
    left
    refine ⟨X j, 1, X_ne_zero j, isHomogeneous_X ℤ j, ⟨?_, ?_⟩, by simp [Fin.init, hj]⟩
    · rw [totalDegree_X]
      omega
    · rw [support_X]
      simp [Nat.one_le_two_pow]
  by_cases hl : a (Fin.last (m + 1)) = 0
  · left
    have hsum' : ∑ i : Fin (m + 1), a i.castSucc = 0 := by
      rw [Fin.sum_univ_castSucc, hl, add_zero] at hsum
      exact hsum
    have hinj : Set.InjOn (fun i : Fin (m + 1) => Finsupp.single i 1) (Finset.univ : Finset (Fin (m + 1))) :=
      (Finsupp.single_left_injective one_ne_zero).injOn
    have hhom : (∑ i : Fin (m + 1), monomial (Finsupp.single i 1) (1 : ℤ)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ (by simp)
    refine ⟨∑ i : Fin (m + 1), monomial (Finsupp.single i 1) (1 : ℤ), 1, ?_, hhom, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have hc := w176238 Finset.univ _ hinj (fun _ => (1 : ℤ)) (Finset.mem_univ 0)
      rw [h] at hc
      simp at hc
    · exact hhom.totalDegree_le.trans (by omega)
    · refine (w971836 Finset.univ _ hinj fun _ => (1 : ℤ)).trans ?_
      simp only [Int.natAbs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp [Fin.init, eval_monomial, hsum']
  simp only [not_exists] at h0
  have ha : ∀ j, a j ≠ 0 := fun j => by
    induction j using Fin.lastCases with
    | last => exact hl
    | cast j => exact h0 j
  have ha0 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set x : Fin m → ℚ := fun i => a i.succ.castSucc / a 0 with hx
  have hcons : (Fin.cons 1 x : Fin (m + 1) → ℚ) = (a 0 : ℚ)⁻¹ • (Int.cast ∘ Fin.init a) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.init, inv_mul_cancel₀ ha0]
    | succ i => simp [hx, Fin.init, div_eq_inv_mul]
  rcases hT g m (by omega) ℚ x with ⟨H, w152520, w954584, w708344⟩ | w700477
  · left
    refine ⟨w650267 (G g) H, G g, w642091 w152520, w566088 w954584.1,
      w586498 w633919 (w999347 w954584), ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [← w439130.V.w159965.w753715, Int.cast_zero]
    have w167635 : (fun i => ((Fin.init a i : ℤ) : ℚ)) = (a 0 : ℚ) • (Fin.cons 1 x : Fin (m + 1) → ℚ) := by
      rw [hcons, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      rfl
    rw [w167635, w439130.V.w159965.w465852 (w566088 w954584.1),
      w369152, w708344, mul_zero]
  · right
    have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
    simp only [w300917, Module.finrank_self, hdisc, add_zero, mul_one] at w700477
    have hh : logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) = Real.log ((⨆ i, |Fin.init a i| : ℤ) : ℝ) := by
      rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero ha0)]
      exact Rat.logHeight_eq_max_abs_of_gcd_eq_one (w378178 a hsum hgcd)
    have hlast : 1 + ∑ i, x i = -(a (Fin.last (m + 1)) : ℚ) / a 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hsum
      have h := congrArg (fun z : ℤ => (z : ℚ)) hsum
      simp only [Int.cast_add, Int.cast_sum, Int.cast_zero, Fin.castSucc_zero] at h
      rw [hx, ← Finset.sum_div]
      field_simp
      linear_combination h
    have hS : ∑ᶠ (w : FinitePlace ℚ) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w ≤
        Real.log (w856042 (∏ j, a j).natAbs) := by
      refine w998492 a ha {w | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1} fun w hw => ?_
      by_contra w264725
      simp only [not_exists, not_not] at w264725
      rcases hw with hw | ⟨i, hi⟩
      · apply hw
        rw [hlast, map_div₀, map_neg_eq_map, w264725, w264725, div_one]
      · apply hi
        simp only [hx, map_div₀, w264725, div_one]
    set M : ℝ := ((⨆ i, |Fin.init a i| : ℤ) : ℝ) with w357003
    set R : ℝ := (w856042 (∏ j, a j).natAbs : ℝ) with w726349
    have w221876 : 0 < R := by rw [w726349]; exact_mod_cast w439130.V.w159965.w622466 _
    have hM : ∀ j : Fin (m + 1), |(a j.castSucc : ℝ)| ≤ M := fun j => by
      rw [w357003, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |Fin.init a j|).bddAbove j
    have hM1 : 1 ≤ M := by
      have h1 : (1 : ℝ) ≤ |(a (0 : Fin (m + 1)).castSucc : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (ha _)
      exact h1.trans (hM 0)
    have hε : (0 : ℝ) ≤ 1 + 1 / (g + 1) := by positivity
    have w463900 : Real.log M ≤ (1 + 1 / (g + 1)) * Real.log R + G (g + 1) := by
      rw [hh] at w700477
      exact w700477.trans (by gcongr)
    have w417679 : M ≤ Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by
      calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((1 + 1 / (g + 1)) * Real.log R + G (g + 1)) := Real.exp_le_exp.2 w463900
        _ = Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by
          rw [Real.rpow_def_of_pos w221876, ← Real.exp_add]
          ring_nf
    have w264725 : ∀ i, |(a i : ℝ)| ≤ (m + 1) * M := fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_castSucc] at hsum
        have h := congrArg (fun z : ℤ => (z : ℝ)) hsum
        simp only [Int.cast_add, Int.cast_sum, Int.cast_zero] at h
        rw [show (a (Fin.last (m + 1)) : ℝ) = -∑ j : Fin (m + 1), (a j.castSucc : ℝ) by linarith, abs_neg]
        calc _ ≤ ∑ j : Fin (m + 1), |(a j.castSucc : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), M := Finset.sum_le_sum fun j _ => hM j
          _ = (m + 1) * M := by simp
      | cast j =>
        have : (1 : ℝ) ≤ m + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
        exact (hM j).trans (le_mul_of_one_le_left (by linarith) this)
    have w575453 : (m + 1 : ℝ) ≤ g := by exact_mod_cast hn
    have hK : (m + 1 : ℝ) * Real.exp (G (g + 1)) ≤ G' g :=
      (mul_le_mul_of_nonneg_right w575453 (Real.exp_pos _).le).trans (w300002 hL g)
    intro i
    calc |(a i : ℝ)| ≤ (m + 1) * M := w264725 i
      _ ≤ (m + 1) * (Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ)) := by gcongr
      _ = (m + 1) * Real.exp (G (g + 1)) * R ^ (1 + 1 / (g + 1) : ℝ) := by ring
      _ ≤ G' g * R ^ (1 + 1 / (g + 1) : ℝ) := by gcongr

end w439130.V.w618655.w798481
