module

public import P.M15303
public import P.M50845

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial IntermediateField Module w387988.w897473

namespace w583915

variable {K : Type} [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ)

theorem w977031 {c : ℚ} (hc : c ≠ 0) (x : LaurentSeries ℚ) : (c • x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← HahnSeries.C_mul_eq_smul, HahnSeries.order_mul (HahnSeries.C_ne_zero hc) hx, HahnSeries.order_C, zero_add]

theorem w352449 (c : ℚ) : ι (algebraMap ℚ K c) = HahnSeries.C c := by
  rw [AlgHom.commutes, eq_ratCast (algebraMap ℚ (LaurentSeries ℚ)) c,
    eq_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) c]

theorem w571571 (c : ℚ) (f : K) : ι (c • f) = c • ι f := by
  rw [Algebra.smul_def, map_mul, w352449, HahnSeries.C_mul_eq_smul]

theorem w233286 (c : ℚ) : 0 ≤ (ι (algebraMap ℚ K c)).order := by
  rw [w352449, HahnSeries.order_C]

def w045661 (j : ℕ) : Submodule ℚ K where
  carrier := {f | w240716 ι j f}
  zero_mem' := ⟨by simp, fun O _ => .inl (zero_mem O)⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · rw [map_add]
      by_cases h : ι f + ι g = 0
      · rw [h, HahnSeries.order_zero]; omega
      · exact le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h)
    · rcases hf' O hO with h₁ | h₁
      · rcases hg' O hO with h₂ | h₂
        · exact .inl (add_mem h₁ h₂)
        · exact .inr h₂
      · exact .inr h₁
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · by_cases hc : c = 0
      · simp [hc]
      · rw [w571571, w977031 hc]; exact hf
    · rcases hf' O hO with h₁ | h₁
      · exact .inl (by rw [Algebra.smul_def]; exact mul_mem (hO c) h₁)
      · exact .inr h₁

theorem w844050 {j : ℕ} {f : K} : f ∈ w045661 ι j ↔ w240716 ι j f := Iff.rfl

theorem w759247 {i j : ℕ} {f : K} (hf : f ∈ w045661 ι i) (hij : i ≤ j) : f ∈ w045661 ι j :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem w961693 (j : ℕ) (c : ℚ) : algebraMap ℚ K c ∈ w045661 ι j :=
  ⟨le_trans (by omega) (w233286 ι c), fun _ hO => .inl (hO c)⟩

theorem w913114 (j : ℕ) : (1 : K) ∈ w045661 ι j := by
  simpa using w961693 ι j 1

theorem w891181 {i j : ℕ} {f g : K} (hf : f ∈ w045661 ι i) (hg : g ∈ w045661 ι j) : f * g ∈ w045661 ι (i + j) := by
  refine ⟨?_, fun O hO => ?_⟩
  · rw [map_mul]
    by_cases h₁ : ι f = 0
    · rw [h₁, zero_mul, HahnSeries.order_zero]; omega
    by_cases h₂ : ι g = 0
    · rw [h₂, mul_zero, HahnSeries.order_zero]; omega
    rw [HahnSeries.order_mul h₁ h₂]
    have := hf.1; have := hg.1; push_cast; omega
  · rcases hf.2 O hO with h₁ | h₁
    · rcases hg.2 O hO with h₂ | h₂
      · exact .inl (mul_mem h₁ h₂)
      · exact .inr h₂
    · exact .inr h₁

theorem w278269 {j : ℕ} {f : K} (hf : f ∈ w045661 ι j) (k : ℕ) : f ^ k ∈ w045661 ι (k * j) := by
  induction k with
  | zero => simpa using w961693 ι 0 1
  | succ k ih => rw [pow_succ, add_one_mul]; exact w891181 ι ih hf

theorem w879533 (hK : w030724 ℚ K) {f : K} (hf : f ∈ w045661 ι 0) :
    ∃ c : ℚ, algebraMap ℚ K c = f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases hf.2 O (fun c => hO ⟨c, rfl⟩) with h | h
    · exact h
    · exact (h f).2 (by simpa using hf.1)
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hm, hp⟩ := (mem_integralClosure_iff _ _).1 (Subalgebra.mem_toSubring.1 hmem)
  have hlift : p.map (Subring.closure (Set.range (algebraMap ℚ K))).subtype ∈ lifts (algebraMap ℚ K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact RingHom.mem_range.1 ((Subring.closure_le.2 fun x hx => RingHom.mem_range.2 hx :
      Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range) (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (hm.map _)
  refine hK.2 f ⟨q, hqm.ne_zero, ?_⟩
  rw [aeval_def, ← eval_map, hq, eval_map]
  exact hp

theorem w302107 {k : ℕ} {f : K} (hf : f ∈ w045661 ι (k + 1))
    (ho : (ι f).order ≠ -((k + 1 : ℕ) : ℤ)) : f ∈ w045661 ι k :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem w710759 {k : ℕ} {f w : K} (hf : f ∈ w045661 ι (k + 1)) (hw : w ∈ w045661 ι (k + 1))
    (hwo : (ι w).order = -((k + 1 : ℕ) : ℤ)) :
    f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ w045661 ι k := by
  have hw0 : ι w ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hwo; omega
  have w351557 : (ι w).coeff (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [← hwo, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.2 hw0
  have hg : f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ w045661 ι (k + 1) :=
    sub_mem hf (Submodule.smul_mem _ _ hw)
  refine w302107 ι hg fun heq => ?_
  have hc : (ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w)).coeff
      (-((k + 1 : ℕ) : ℤ)) = 0 := by
    rw [map_sub, w571571, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ w351557,
      sub_self]
  have h0 : ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at heq; omega
  exact HahnSeries.leadingCoeff_ne_zero.2 h0 (by rw [HahnSeries.leadingCoeff_eq, heq, hc])

theorem w624136 (hK : w030724 ℚ K) (W : Submodule ℚ K) (hW : (1 : K) ∈ W) (m : ℕ)
    (w424931 : ∀ k < m, ∀ f ∈ w045661 ι (k + 1), (ι f).order = -((k + 1 : ℕ) : ℤ) →
      ∃ w ∈ W, w ∈ w045661 ι (k + 1) ∧ (ι w).order = -((k + 1 : ℕ) : ℤ)) : w045661 ι m ≤ W := by
  induction m with
  | zero =>
    intro f hf
    obtain ⟨c, rfl⟩ := w879533 ι hK hf
    rw [Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem c hW
  | succ m ih =>
    have ih' := ih fun k hk => w424931 k (by omega)
    intro f hf
    by_cases ho : (ι f).order = -((m + 1 : ℕ) : ℤ)
    · obtain ⟨w, w293587, hw, hwo⟩ := w424931 m (by omega) f hf ho
      have := W.add_mem (ih' (w710759 ι hf hw hwo))
        (W.smul_mem ((ι f).coeff (-((m + 1 : ℕ) : ℤ)) / (ι w).coeff (-((m + 1 : ℕ) : ℤ))) w293587)
      rwa [sub_add_cancel] at this
    · exact ih' (w302107 ι hf ho)

theorem w916673 {O : ValuationSubring K} {P : Subalgebra ℚ K} (hP : ∀ x ∈ P, x ∈ O) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  let φ : P →+* Subring.closure (O : Set K) :=
    { toFun := fun a => ⟨a, Subring.subset_closure (hP a a.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring :=
    ⟨p.map φ, hm.map φ, by rw [eval₂_map]; exact hp⟩
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩

theorem w449909 {n : ℕ} (b : Fin n → K) {V : Submodule ℚ K}
    (h : V ≤ Submodule.span ℚ (Set.range b)) : finrank ℚ V ≤ n := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  exact (Submodule.finrank_mono h).trans ((finrank_range_le_card b).trans (by simp))

theorem w477668 (hK : w030724 ℚ K) {s : K} (hs : s ∈ w045661 ι 1) (hso : (ι s).order = -1) : ℚ⟮s⟯ = ⊤ := by
  have w462571 : ∀ k : ℕ, s ^ k ∈ w045661 ι k ∧ (ι (s ^ k)).order = -((k : ℕ) : ℤ) := fun k =>
    ⟨by simpa using w278269 ι hs k, by rw [map_pow, HahnSeries.order_pow, hso]; simp⟩
  have hW : ∀ m, w045661 ι m ≤ Subalgebra.toSubmodule (Algebra.adjoin ℚ {s}) := fun m =>
    w624136 ι hK _ (Subalgebra.one_mem _) m fun k _ _ _ _ =>
      ⟨s ^ (k + 1), Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ s) _, (w462571 (k + 1)).1,
        (w462571 (k + 1)).2⟩
  have w592256 : Transcendental ℚ s := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 s halg
    have := w233286 ι c
    rw [hc, hso] at this
    omega
  have halg : Algebra.IsAlgebraic ℚ⟮s⟯ K := w437526.v248178 hK w592256
  refine eq_top_iff.2 fun f _ => ?_
  have hf : IsAlgebraic (Algebra.adjoin ℚ {s}) f :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic f)
  obtain ⟨y, hy0, hyi⟩ := hf.exists_integral_multiple
  have hgf : y • f = (y : K) * f := rfl
  have hg : y • f ∈ w045661 ι (-(ι (y • f)).order).toNat := by
    refine ⟨by have := Int.self_le_toNat (-(ι (y • f)).order); omega, fun O hO => ?_⟩
    rcases hs.2 O hO with h | h
    · refine .inl (w916673 (fun x hx => ?_) hyi)
      let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) : Algebra.adjoin ℚ {s} ≤ S) hx
    · exact .inr h
  have hgmem : y • f ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ (hW _ hg)
  have w441031 : (y : K) ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ y.2
  have w049452 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have : f = y • f / y := by rw [hgf, mul_div_cancel_left₀ _ w049452]
  rw [this]
  exact div_mem hgmem w441031

end w583915

open w583915 in
theorem w301892 : w583915 := by
  intro K _ _ ι hK hV
  by_cases w706694 : ∃ s, w240716 ι 1 s ∧ (ι s).order = -1
  · obtain ⟨s, hs, hso⟩ := w706694
    exact .inl ⟨s, hs, hso, w477668 ι hK hs hso⟩
  right
  push Not at w706694
  have w313712 : ∀ f ∈ w045661 ι (0 + 1), (ι f).order = -((0 + 1 : ℕ) : ℤ) → False := fun f hf ho =>
    w706694 f hf (by simpa using ho)
  obtain ⟨u, hu, huo⟩ : ∃ u ∈ w045661 ι 2, (ι u).order = -2 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, w534393⟩ := hV 2
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K)]) := by
      intro f hf
      have h1 : f ∈ w045661 ι 1 := w302107 ι (k := 1) (w534393 f hf) (by simpa using hnone f (w534393 f hf))
      have h0 : f ∈ w045661 ι 0 := w302107 ι (k := 0) h1 (by simpa using w706694 f h1)
      obtain ⟨c, rfl⟩ := w879533 ι hK h0
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
    have := w449909 _ hle
    omega
  obtain ⟨v, w573381, hvo⟩ : ∃ v ∈ w045661 ι 3, (ι v).order = -3 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, w534393⟩ := hV 3
    have w418967 : w045661 ι 2 ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) :=
      w624136 ι hK (Submodule.span ℚ (Set.range ![(1 : K), u])) (Submodule.subset_span ⟨0, rfl⟩) 2 fun k hk f hf ho => by
        interval_cases k
        · exact (w313712 f hf ho).elim
        · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) := fun f hf =>
      w418967 (w302107 ι (k := 2) (w534393 f hf) (by simpa using hnone f (w534393 f hf)))
    have := w449909 _ hle
    omega
  have hu0 : ι u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at huo; omega
  have w961853 : ι v ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hvo; omega
  have w418967 : w045661 ι 6 ≤ Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]) :=
    w624136 ι hK (Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]))
      (Submodule.subset_span ⟨0, rfl⟩) 6 fun k hk f hf ho => by
      interval_cases k
      · exact (w313712 f hf ho).elim
      · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
      · exact ⟨v, Submodule.subset_span ⟨2, rfl⟩, w573381, by rw [hvo]; norm_num⟩
      · exact ⟨u ^ 2, Submodule.subset_span ⟨3, rfl⟩, w759247 ι (w278269 ι hu 2) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
      · exact ⟨u * v, Submodule.subset_span ⟨4, rfl⟩, w759247 ι (w891181 ι hu w573381) (by norm_num),
          by rw [map_mul, HahnSeries.order_mul hu0 w961853, huo, hvo]; norm_num⟩
      · exact ⟨u ^ 3, Submodule.subset_span ⟨5, rfl⟩, w759247 ι (w278269 ι hu 3) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
  have w291978 : v ^ 2 ∈ w045661 ι 6 := w759247 ι (w278269 ι w573381 2) (by norm_num)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (w418967 w291978)
  simp [Fin.sum_univ_six] at hc
  have h5 : c 5 ≠ 0 := by
    intro h5
    rw [h5, zero_smul, add_zero] at hc
    have hmem : v ^ 2 ∈ w045661 ι 5 := by
      rw [← hc]
      refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
      · exact w913114 ι 5
      · exact w759247 ι hu (by norm_num)
      · exact w759247 ι w573381 (by norm_num)
      · exact w759247 ι (w278269 ι hu 2) (by norm_num)
      · exact w759247 ι (w891181 ι hu w573381) (by norm_num)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow, hvo] at this
    norm_num at this
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨u', rfl⟩ : ∃ u' : K, u' = c 5 • u := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = c 5 • (v - (c 4 / 2) • u - (c 2 / 2) • (1 : K)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℚ[X], P = X ^ 3 + (C (c 3 + c 4 ^ 2 / 4) * X ^ 2 + C (c 5 * (c 1 + c 2 * c 4 / 2)) * X +
      C (c 5 ^ 2 * (c 0 + c 2 ^ 2 / 4))) := ⟨_, rfl⟩
  have w194724 : c 5 • u ∈ w045661 ι 2 := Submodule.smul_mem _ _ hu
  have w576915 : (ι (c 5 • u)).order = -2 := by rw [w571571, w977031 h5, huo]
  have w039333 : v' ∈ w045661 ι 3 := by
    rw [hv']
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem w573381 (Submodule.smul_mem _ _ (w759247 ι hu (by norm_num))))
      (Submodule.smul_mem _ _ (w913114 ι 3)))
  have w572590 : v' ^ 2 = aeval (c 5 • u) P := by
    rw [hv', hP]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, mul_one, map_div₀, map_ofNat]
      at hc ⊢
    linear_combination (-(algebraMap ℚ K (c 5)) ^ 2) * hc
  have w795580 : P.natDegree = 3 := by rw [hP]; compute_degree!
  have w295639 : P.Monic := by rw [hP]; monicity!
  refine ⟨c 5 • u, v', P, w194724, w039333, w576915, w295639, w795580, ?_, w572590⟩
  rw [PerfectField.separable_iff_squarefree]
  intro p hp
  by_contra hpu
  have hP0 : P ≠ 0 := w295639.ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; rw [mul_zero, zero_dvd_iff] at hp; exact hP0 hp
  have w350140 : p.natDegree = 1 := by
    have h1 := natDegree_le_of_dvd hp hP0
    rw [natDegree_mul hp0 hp0, w795580] at h1
    have h2 : p.natDegree ≠ 0 := fun h => hpu (by
      rw [eq_C_of_natDegree_eq_zero h]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h' => hp0 (by rw [eq_C_of_natDegree_eq_zero h, h', C_0])))
    omega
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, w350140]; rfl)
  obtain ⟨q, hq⟩ : (X - C r) ^ 2 ∣ P := by
    rw [pow_two]; exact (mul_dvd_mul (dvd_iff_isRoot.2 hr) (dvd_iff_isRoot.2 hr)).trans hp
  have w190203 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hP0 hq
  have w877104 : q.natDegree = 1 := by
    have := congrArg natDegree hq
    rw [w795580, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) w190203, natDegree_pow, natDegree_X_sub_C] at this
    omega
  have w094685 : q.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 w190203
    rwa [leadingCoeff, w877104] at this
  have hA1 : algebraMap ℚ K (q.coeff 1) ≠ 0 := (_root_.map_ne_zero _).2 w094685
  have hqf := eq_X_add_C_of_natDegree_le_one w877104.le
  have w860678 : c 5 • u - algebraMap ℚ K r ≠ 0 := by
    intro h
    have := w233286 ι r
    rw [← sub_eq_zero.1 h, w576915] at this
    norm_num at this
  obtain ⟨g, hg⟩ : ∃ g : K, g = v' / (c 5 • u - algebraMap ℚ K r) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = algebraMap ℚ K (q.coeff 1) * (c 5 • u) + algebraMap ℚ K (q.coeff 0) := by
    have h := w572590
    rw [hq, map_mul, map_pow, map_sub, aeval_X, aeval_C, hqf] at h
    rw [hg, div_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 w860678)]
    simp only [map_add, map_mul, aeval_X, aeval_C]
  have hconst : ∀ k : ℚ, g ≠ algebraMap ℚ K k := by
    intro k hk
    rw [hk] at hg2
    have w309583 : c 5 • u = algebraMap ℚ K ((k ^ 2 - q.coeff 0) / q.coeff 1) := by
      rw [map_div₀, map_sub, map_pow, eq_div_iff hA1]
      linear_combination -hg2
    have := w233286 ι ((k ^ 2 - q.coeff 0) / q.coeff 1)
    rw [← w309583, w576915] at this
    norm_num at this
  have hg0 : g ≠ 0 := by simpa using hconst 0
  have w937357 : ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
      g ∈ O ∨ ∀ w, w ∈ O ↔ 0 ≤ (ι w).order := by
    intro O hO
    rcases w194724.2 O hO with h₁ | h₁
    · left
      have hsq : g ^ 2 ∈ O := by rw [hg2]; exact add_mem (mul_mem (hO _) h₁) (hO _)
      rcases O.mem_or_inv_mem g with h₂ | h₂
      · exact h₂
      · have : g = g ^ 2 * g⁻¹ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hg0, mul_one]
        rw [this]; exact mul_mem hsq h₂
    · exact .inr h₁
  have hlo : -2 ≤ 2 * (ι g).order := by
    have hmem : g ^ 2 ∈ w045661 ι 2 := by
      rw [hg2]
      exact add_mem (by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ w194724) (w961693 ι 2 _)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow] at this
    simpa using this
  by_cases hnn : 0 ≤ (ι g).order
  · obtain ⟨k, hk⟩ := w879533 ι hK ⟨by simpa using hnn, w937357⟩
    exact hconst k hk.symm
  · exact w706694 g ⟨by push_cast; omega, w937357⟩ (by omega)

end w387988.w530595
