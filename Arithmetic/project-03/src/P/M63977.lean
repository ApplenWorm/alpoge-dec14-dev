module
public import P.M41659
public import P.M90545
public import P.M10811
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w679935 {ι : Type*} (F : ι → w034115 g) (Q : MvPolynomial ι ℂ) (x : w144373 g) :
    (MvPolynomial.aeval F Q).1 x = MvPolynomial.eval (fun i => (F i).1 x) Q := by
  change w999892.v080867 x (MvPolynomial.aeval F Q) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

private theorem w007899 {ι : Type*} [Fintype ι] {k d : ℕ} {F : ι → w034115 g}
    (hF : ∀ i, w912376 k (F i)) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous d) :
    w912376 (k * d) (MvPolynomial.aeval F Q) := by
  choose f hf using hF
  refine ⟨fun τ => MvPolynomial.eval (fun i => f i τ) Q, fun x => ?_⟩
  rw [w679935]
  change _ = _ * MvPolynomial.eval (fun i => f i (w144437 x.1)) Q
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ i, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.mp hm)
  simp_rw [hf, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    w795580]
  ring

private theorem w000047 {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    {F : ι → w034115 g} (hF : ∀ i, w912376 k (F i)) {Q : MvPolynomial ι ℂ}
    (hQ : MvPolynomial.aeval F Q = 0) (d : ℕ) :
    MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) = 0 := by
  classical
  set G : ℕ → w034115 g := fun e =>
    if k ∣ e then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent (e / k) Q) else 0 with w281082
  have hG : ∀ e, w912376 e (G e) := by
    intro e
    by_cases he : k ∣ e
    · simp only [w281082, he, ↓reduceIte]
      have := w007899 hF (MvPolynomial.homogeneousComponent_isHomogeneous (e / k) Q)
      rwa [Nat.mul_div_cancel' he] at this
    · simp only [w281082, he, ↓reduceIte]
      exact w583883 e
  have hsum : ∀ N, ∑ e ∈ Finset.range (k * N), G e =
      ∑ d ∈ Finset.range N, MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp [w281082, Nat.mul_div_cancel_left _ hk]
      · intro j hj hj0
        have : ¬ k ∣ k * N + j := by
          rw [Nat.dvd_add_right (dvd_mul_right k N)]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj)
        simp [w281082, this]
      · intro h
        exact absurd (Finset.mem_range.2 hk) h
  have h0 : ∑ e ∈ Finset.range (k * (Q.totalDegree + 1)), G e = 0 := by
    rw [hsum, ← map_sum, MvPolynomial.sum_homogeneousComponent, hQ]
  by_cases hd : d < Q.totalDegree + 1
  · have := w521681 hG h0 (k * d) (Nat.mul_lt_mul_of_pos_left hd hk)
    simpa [w281082, Nat.mul_div_cancel_left _ hk] using this
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), map_zero]

private theorem w755661 {N : Type*} [DecidableEq N] {p δ : MvPolynomial N ℂ} (hδ : δ ≠ 0)
    (i : N) (b : (N → ℂ) → ℝ) (hb : ∀ w t, b (Function.update w i t) = b w)
    (hp : ∀ w, MvPolynomial.eval w δ ≠ 0 → ‖MvPolynomial.eval w p‖ ≤ b w) : i ∉ p.vars := by
  classical
  intro hi
  set e := Equiv.optionSubtypeNe i with he
  let σ := {j // j ≠ i}
  let opt : MvPolynomial N ℂ → Polynomial (MvPolynomial σ ℂ) := fun q =>
    MvPolynomial.optionEquivLeft ℂ σ (MvPolynomial.rename e.symm q)
  have w808703 : Function.Injective opt := (MvPolynomial.optionEquivLeft ℂ σ).injective.comp
    (MvPolynomial.rename_injective _ e.symm.injective)
  have heval : ∀ (q : MvPolynomial N ℂ) (s : σ → ℂ) (t : ℂ),
      MvPolynomial.eval (fun j => Option.elim (e.symm j) t s) q =
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval s) (opt q)) := by
    intro q s t
    rw [← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename]
    rfl
  have w500772 : ∀ (s : σ → ℂ) (t : ℂ), (fun j => Option.elim (e.symm j) t s) =
      Function.update (fun j => Option.elim (e.symm j) 0 s) i t := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [he]
    · rw [Function.update_of_ne hj, he, Equiv.optionSubtypeNe_symm_of_ne hj]
      rfl
  obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
  have hcoeff : (opt p).coeff (m i) ≠ 0 := by
    intro h0
    have := MvPolynomial.optionEquivLeft_coeff_some_coeff_none (R := ℂ) (S₁ := σ)
      (Finsupp.mapDomain e.symm m) (MvPolynomial.rename e.symm p)
    rw [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] at this
    have hnone : (Finsupp.mapDomain e.symm m) none = m i := by
      rw [← Equiv.optionSubtypeNe_symm_self i, ← he, Finsupp.mapDomain_apply_of_injective e.symm.injective]
    rw [hnone] at this
    change ((opt p).coeff (m i)).coeff _ = _ at this
    rw [h0] at this
    exact (MvPolynomial.mem_support_iff.1 hm) (by simpa using this.symm)
  have w795580 : 0 < (opt p).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hmi))
      (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hp0 : opt p ≠ 0 := fun h => by simp [h] at w795580
  have w583366 : opt 0 = 0 := by simp [opt]
  have w522544 : opt δ ≠ 0 := fun h => hδ (w808703 (h.trans w583366.symm))
  obtain ⟨s, hs⟩ : ∃ s : σ → ℂ,
      MvPolynomial.eval s ((opt p).leadingCoeff * (opt δ).leadingCoeff) ≠ 0 := by
    by_contra! h
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp0) (Polynomial.leadingCoeff_ne_zero.2 w522544) ?_
    exact MvPolynomial.funext fun x => by simpa using h x
  rw [map_mul] at hs
  set q := Polynomial.map (MvPolynomial.eval s) (opt p)
  set d := Polynomial.map (MvPolynomial.eval s) (opt δ)
  have hq : 0 < q.degree := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul hs)]
    exact w795580
  have hd : d ≠ 0 := by
    intro h
    have := Polynomial.degree_map_eq_of_leadingCoeff_ne_zero (MvPolynomial.eval s) (right_ne_zero_of_mul hs)
    rw [show Polynomial.map (MvPolynomial.eval s) (opt δ) = d from rfl, h, Polynomial.degree_zero, eq_comm,
      Polynomial.degree_eq_bot] at this
    exact w522544 this
  have hz : Filter.Tendsto (fun x : ℝ => ‖(x : ℂ)‖) Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.congr (fun x => (Complex.norm_real x).symm) tendsto_norm_atTop_atTop
  have h1 := (q.tendsto_norm_atTop hq hz).eventually_gt_atTop (b fun j => Option.elim (e.symm j) 0 s)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, d.eval (x : ℂ) ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (∑ z ∈ d.roots.toFinset, ‖z‖)] with x hx w432456
    have hmem : (x : ℂ) ∈ d.roots.toFinset := by simp [Polynomial.mem_roots hd, w432456]
    have hle := Finset.single_le_sum (fun z _ => norm_nonneg z) hmem
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    linarith [le_abs_self x]
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  have hw := hp _ (by rw [heval]; exact hx2)
  rw [heval, w500772 s x, hb] at hw
  linarith

private theorem w053921 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {r : ℕ} {v : Fin r → A} (w573381 : AlgebraicIndependent ℂ v) :
    ∃ (n : ℕ) (z : Fin n → A) (emb : Fin r → Fin n), Function.Injective emb ∧ z ∘ emb = v ∧
      AlgebraicIndependent ℂ z ∧ Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A := by
  obtain ⟨t, hvt, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (s := Set.range v) w573381.to_subtype_range
  have : Finite t := by
    have h1 := ht.lift_cardinalMk_eq_trdeg
    have h2 := trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := A)
    rw [Cardinal.lift_id, Cardinal.lift_id] at h1
    rw [← h1] at h2
    exact Cardinal.mk_lt_aleph0_iff.1 h2
  let e := (Finite.equivFin t).symm
  refine ⟨Nat.card t, fun i => (e i : A), fun j => e.symm ⟨v j, hvt (Set.mem_range_self j)⟩,
    fun j j' w610183 => w573381.injective (congrArg Subtype.val (e.symm.injective w610183)), ?_,
    ht.1.comp e e.injective, ?_⟩
  · funext j
    change ((e (e.symm _) : t) : A) = v j
    rw [Equiv.apply_symm_apply]
  · have hrange : Set.range (fun i => (e i : A)) = Set.range ((↑) : t → A) :=
      e.surjective.range_comp _
    rw [hrange]
    exact ht.isAlgebraic

private theorem w247572 {N : Type*} [Fintype N] (p : MvPolynomial N ℂ) :
    Differentiable ℂ fun w : N → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

private theorem exists_eval₂_eq_zero {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (a : A) :
    ∃ q : Polynomial (MvPolynomial (Fin n) ℂ), q ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a q = 0 := by
  obtain ⟨q, w190203, hq⟩ := halg.isAlgebraic a
  refine ⟨q.map hz.aevalEquiv.symm.toRingEquiv.toRingHom,
    (Polynomial.map_ne_zero_iff hz.aevalEquiv.symm.injective).2 w190203, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (MvPolynomial.aeval z).toRingHom.comp hz.aevalEquiv.symm.toRingEquiv.toRingHom =
      algebraMap (↥(Algebra.adjoin ℂ (Set.range z))) A := by
    ext y
    change MvPolynomial.aeval z (hz.aevalEquiv.symm y) = _
    rw [← hz.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  rw [hcomp, ← Polynomial.aeval_def, hq]

private theorem w375469 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (a : A) :
    ∃ μ : Polynomial (MvPolynomial (Fin n) ℂ), Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a μ = 0 ∧
      Irreducible (μ.map (algebraMap (MvPolynomial (Fin n) ℂ) (FractionRing (MvPolynomial (Fin n) ℂ)))) := by
  classical
  obtain ⟨q, w190203, hq⟩ := exists_eval₂_eq_zero hz halg a
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod w190203
  set ev := Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℂ) z).toRingHom a
  have w728137 : ev (UniqueFactorizationMonoid.factors q).prod = 0 := by
    have : ev ((UniqueFactorizationMonoid.factors q).prod * u) = 0 := by
      rw [hu]
      exact hq
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (ev.isUnit_map u.isUnit).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at w728137
  obtain ⟨μ, hμ, hμ0⟩ := w728137
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor μ hμ
  refine ⟨μ, hμ0, ?_⟩
  have w795580 : μ.natDegree ≠ 0 := by
    intro h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h
    have hc : MvPolynomial.aeval z (μ.coeff 0) = 0 := by
      have := hμ0
      rw [hC] at this
      simpa [ev] using this
    have hc0 : μ.coeff 0 = 0 := (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ℂ) z)).1 hz _ hc
    exact hirr.ne_zero (by rw [hC, hc0, map_zero])
  exact (hirr.isPrimitive w795580).irreducible_iff_irreducible_map_fraction_map.1 hirr

private theorem w945404 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) {a : A} (ha : a ≠ 0) :
    ∃ ρ : Polynomial (MvPolynomial (Fin n) ℂ), ρ.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a ρ = 0 := by
  obtain ⟨q, w190203, hq⟩ := exists_eval₂_eq_zero hz halg a
  obtain ⟨ρ, hρ, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q w190203 0
  refine ⟨ρ, by simpa [Polynomial.X_dvd_iff] using hdvd, ?_⟩
  rw [hρ, Polynomial.eval₂_mul] at hq
  exact (mul_eq_zero.1 hq).resolve_left (by simp [ha])

private theorem w816093 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {r : ℕ} {v : Fin r → A} (w573381 : AlgebraicIndependent ℂ v) {δ P : A} (hδ : δ ≠ 0)
    {B : ℝ} {K : ℕ} (hb : ∀ φ : A →ₐ[ℂ] ℂ, φ δ ≠ 0 → ‖φ P‖ ≤ B * (1 + ‖fun j => φ (v j)‖) ^ K) :
    ∃ (m : ℕ) (c : ℕ → MvPolynomial (Fin r) ℂ),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval v (c j) * P ^ j = 0 := by
  classical
  obtain ⟨n, z, emb, w246726, w525928, hz, halg⟩ := w053921 w573381
  obtain ⟨μ, hμ, hirr⟩ := w375469 hz halg P
  obtain ⟨ρ, w401770, hρ⟩ := w945404 hz halg hδ
  obtain ⟨h, w767044, hlift⟩ := w513959 z hz halg P μ hμ hirr
  have hμ0 : μ ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, Polynomial.map_zero])
  set a := μ.leadingCoeff with ha
  set m := μ.natDegree with hm
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hμ0
  set D := h * ρ.coeff 0 * a with hD
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero w767044 w401770) ha0
  have w838079 : ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 → MvPolynomial.eval w a ≠ 0 := fun w hw =>
    right_ne_zero_of_mul (by rwa [hD, map_mul] at hw)
  have w432456 : ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 → ∀ p₀ : ℂ,
      (μ.map (MvPolynomial.eval w)).eval p₀ = 0 → ‖p₀‖ ≤ B * (1 + ‖w ∘ emb‖) ^ K := by
    intro w hw p₀ hp₀
    rw [hD, map_mul, map_mul] at hw
    obtain ⟨φ, w836293, w653643⟩ := hlift w (left_ne_zero_of_mul (left_ne_zero_of_mul hw)) p₀ hp₀
    have hφc : ∀ c, φ (MvPolynomial.aeval z c) = MvPolynomial.eval w c := by
      intro c
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
      have : (fun i => φ (z i)) = w := funext w836293
      rw [this]
      rfl
    have w792448 : φ δ ≠ 0 := by
      intro h0
      apply right_ne_zero_of_mul (left_ne_zero_of_mul hw)
      have := congrArg φ hρ
      rw [map_zero, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, AlgHom.coe_toRingHom, h0,
        Polynomial.eval₂_at_zero] at this
      rw [← hφc]
      exact this
    have w103759 : (fun j => φ (v j)) = w ∘ emb := by
      funext j
      rw [← w525928]
      exact w836293 (emb j)
    rw [← w653643, ← w103759]
    exact hb φ w792448
  set B₁ := max B 1 with hB₁
  have hcoeff : ∀ j, ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 →
      ‖MvPolynomial.eval w (μ.coeff j) / MvPolynomial.eval w a‖ ≤
        B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m) := by
    intro j w hw
    have hwa := w838079 w hw
    set q := Polynomial.C (MvPolynomial.eval w a)⁻¹ * μ.map (MvPolynomial.eval w) with hq
    have hlead : (μ.map (MvPolynomial.eval w)).leadingCoeff = MvPolynomial.eval w a :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hwa
    have w577688 : q.natDegree = m := by
      rw [hq, Polynomial.natDegree_C_mul (inv_ne_zero hwa),
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hwa]
    have hqm : q.Monic := by
      rw [Polynomial.Monic, hq, Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero hwa)),
        hlead, inv_mul_cancel₀ hwa]
    have hX : 1 ≤ 1 + ‖w ∘ emb‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h3 : ∀ p₀ ∈ (q.map (RingHom.id ℂ)).roots, ‖p₀‖ ≤ B₁ * (1 + ‖w ∘ emb‖) ^ K := by
      intro p₀ hp₀
      rw [Polynomial.map_id, hq, Polynomial.roots_C_mul _ (inv_ne_zero hwa)] at hp₀
      have w713276 : μ.map (MvPolynomial.eval w) ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at hlead
        exact hwa hlead.symm
      have := w432456 w hw p₀ ((Polynomial.mem_roots w713276).1 hp₀)
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
    have hsplit := IsAlgClosed.splits (q.map (RingHom.id ℂ))
    have := Polynomial.coeff_le_of_roots_le j hqm hsplit h3
    rw [Polynomial.map_id, w577688, hq, Polynomial.coeff_C_mul, Polynomial.coeff_map] at this
    rw [div_eq_inv_mul]
    refine this.trans ?_
    have hB1 : 1 ≤ B₁ := le_max_right _ _
    calc (B₁ * (1 + ‖w ∘ emb‖) ^ K) ^ (m - j) * (m.choose j : ℝ)
        ≤ (B₁ * (1 + ‖w ∘ emb‖) ^ K) ^ m * (m.choose j : ℝ) := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hX)
          · omega
      _ = B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m) := by
          rw [mul_pow, ← pow_mul]
          ring
  have w724196 : ∀ j, ∃ c : MvPolynomial (Fin r) ℂ, a * MvPolynomial.rename emb c = μ.coeff j := by
    intro j
    have hdiff : DifferentiableOn ℂ (fun w => MvPolynomial.eval w (μ.coeff j) / MvPolynomial.eval w a)
        {w | MvPolynomial.eval w D ≠ 0} := by
      simp_rw [div_eq_mul_inv]
      exact fun w hw => ((w247572 (μ.coeff j) w).mul
        ((w247572 a w).inv (w838079 w hw))).differentiableWithinAt
    have w305839 : ∀ w : Fin n → ℂ, ‖w ∘ emb‖ ≤ ‖w‖ := fun w =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w (emb i)
    obtain ⟨p, hp⟩ := w790247 hD0 hdiff (C := B₁ ^ m * m.choose j) (K := K * m)
      fun w hw => (hcoeff j w hw).trans (by gcongr; exact w305839 w)
    have hpa : a * p = μ.coeff j := by
      have : (a * p - μ.coeff j) * D = 0 := by
        refine MvPolynomial.funext fun w => ?_
        rw [map_mul, map_zero]
        by_cases hw : MvPolynomial.eval w D = 0
        · rw [hw, mul_zero]
        · rw [map_sub, map_mul, ← hp w hw, mul_div_cancel₀ _ (w838079 w hw), sub_self, zero_mul]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hD0)
    have w211270 : ↑p.vars ⊆ Set.range emb := by
      intro i hi
      by_contra w713276
      refine w755661 hD0 i (fun w => B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m))
        (fun w t => ?_) (fun w hw => ?_) hi
      · have : Function.update w i t ∘ emb = w ∘ emb := by
          funext l
          exact Function.update_of_ne (fun h' => w713276 ⟨l, h'⟩) t w
        rw [this]
      · rw [← hp w hw]
        exact hcoeff j w hw
    obtain ⟨c, hc⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p emb w246726 w211270
    exact ⟨c, by rw [hc, hpa]⟩
  choose c hc using w724196
  refine ⟨m, c, ?_⟩
  have hza : MvPolynomial.aeval z a ≠ 0 := fun h0 =>
    ha0 ((injective_iff_map_eq_zero (MvPolynomial.aeval (R := ℂ) z)).1 hz _ h0)
  refine (mul_eq_zero.1 ?_).resolve_left hza
  have heq := hμ
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at heq
  rw [mul_add, Finset.mul_sum, ← heq, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    change _ = MvPolynomial.aeval z (μ.coeff j) * P ^ j
    rw [← hc j, map_mul, MvPolynomial.aeval_rename, w525928, mul_assoc]

private theorem w741633 {A σ : Type*} [CommRing A] [Algebra ℂ A] (φ : A →ₐ[ℂ] ℂ) (x : σ → A)
    (Q : MvPolynomial σ ℂ) : φ (MvPolynomial.aeval x Q) = MvPolynomial.eval (fun i => φ (x i)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

private theorem w746404 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {ι : Type} [Fintype ι] (F : ι → A)
    (hrel : ∀ Q : MvPolynomial ι ℂ, MvPolynomial.aeval F Q = 0 →
      ∀ d, MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) = 0)
    {δ P : A} (hδ : δ ≠ 0) {C : ℝ} {T : ℕ}
    (hb : ∀ φ : A →ₐ[ℂ] ℂ, φ δ ≠ 0 → ‖φ P‖ ≤ C * ‖fun i => φ (F i)‖ ^ T) :
    ∃ (m : ℕ) (a : ℕ → A), (∀ j, a j ∈ Algebra.adjoin ℂ (Set.range F)) ∧
      P ^ m + ∑ j ∈ Finset.range m, a j * P ^ j = 0 := by
  classical
  obtain ⟨r, l, hind, hint⟩ := w632292 F hrel
  set v : Fin r → A := fun i => ∑ j, (l i j : ℂ) • F j with w573381
  have w172889 : ∀ j, ∃ w773707 : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, ‖φ (F j)‖ ≤ w773707 * ‖fun i => φ (v i)‖ := by
    intro j
    obtain ⟨w353001, Q, -, hQ, heq⟩ := hint j
    obtain ⟨w773707, w303194⟩ := w838388 w353001 Q hQ
    refine ⟨w773707, fun φ => w303194 _ _ ?_⟩
    have := congrArg φ heq
    simp only [map_add, map_pow, map_sum, map_mul, map_zero, w741633] at this
    exact this
  choose w201609 hCf using w172889
  set C₁ := ∑ j, |w201609 j| with hC₁
  have w215285 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => abs_nonneg (w201609 j)
  obtain ⟨m, c, hc⟩ := w816093 hind (P := P) hδ (B := |C| * C₁ ^ T) (K := T) (by
    intro φ hφ
    have hnorm : ‖fun i => φ (F i)‖ ≤ C₁ * ‖fun i => φ (v i)‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      refine (hCf i φ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (w201609 j)) (Finset.mem_univ i))
    calc ‖φ P‖ ≤ C * ‖fun i => φ (F i)‖ ^ T := hb φ hφ
      _ ≤ |C| * ‖fun i => φ (F i)‖ ^ T := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (C₁ * ‖fun i => φ (v i)‖) ^ T := by gcongr
      _ ≤ |C| * C₁ ^ T * (1 + ‖fun i => φ (v i)‖) ^ T := by
        rw [mul_pow, mul_assoc]
        gcongr
        linarith [norm_nonneg fun i => φ (v i)])
  refine ⟨m, fun j => MvPolynomial.aeval v (c j), fun j => ?_, hc⟩
  have w651042 : ∀ i, v i ∈ Algebra.adjoin ℂ (Set.range F) := fun i =>
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _
  have : MvPolynomial.aeval v (c j) ∈ Algebra.adjoin ℂ (Set.range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c j, rfl⟩
  exact Algebra.adjoin_le (Set.range_subset_iff.2 w651042) this

private theorem w037663 {B : Type*} [CommRing B] [Algebra ℂ B] {S : Subalgebra ℂ B}
    {P : B} {m : ℕ} {a : ℕ → B} (ha : ∀ j, a j ∈ S) (hP : P ^ m + ∑ j ∈ Finset.range m, a j * P ^ j = 0) :
    IsIntegral S P := by
  classical
  set b : ℕ → S := fun j => ⟨a j, ha j⟩
  have w795580 : (∑ j ∈ Finset.range m, (Polynomial.C (b j) : Polynomial S) * Polynomial.X ^ j).degree <
      (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun j hj =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  refine ⟨_, Polynomial.monic_X_pow_add w795580, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, b] using hP

theorem w813028 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → w034115 g) (P : w034115 g),
      (∀ i, F i ∈ w544918 g M ∧ w912376 k (F i)) → 0 < k → P ∈ w544918 g M →
      w912376 (k * T) P → (∃ C : ℝ, ∀ x : w144373 g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
      IsIntegral (Algebra.adjoin ℂ (Set.range F)) P := by
  intro ι _ k T F P hF hk hP _ hbound
  have := w291004 hL
  obtain ⟨δ, w522544, hδ⟩ := w291014 hL
  obtain ⟨C, hC⟩ := hbound
  let F' : ι → w544918 g M := fun i => ⟨F i, (hF i).1⟩
  have w107972 : ∀ Q : MvPolynomial ι ℂ,
      ((MvPolynomial.aeval F' Q : w544918 g M) : w034115 g) = MvPolynomial.aeval F Q := by
    intro Q
    change (w544918 g M).val (MvPolynomial.aeval F' Q) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hrel : ∀ Q : MvPolynomial ι ℂ, MvPolynomial.aeval F' Q = 0 →
      ∀ d, MvPolynomial.aeval F' (MvPolynomial.homogeneousComponent d Q) = 0 := by
    intro Q hQ d
    refine Subtype.ext ?_
    rw [w107972]
    refine w000047 hk (fun i => (hF i).2) ?_ d
    have := congrArg Subtype.val hQ
    rwa [w107972] at this
  obtain ⟨m, a, ha, w295639⟩ := w746404 F' hrel (P := ⟨P, hP⟩) w522544 (C := C) (T := T)
    fun φ hφ => by
      obtain ⟨x, -, hx⟩ := hδ φ hφ
      simp only [hx]
      exact hC x
  refine w037663 (a := fun j => (a j : w034115 g)) (fun j => ?_)
    (by simpa using congrArg Subtype.val w295639)
  have : (a j : w034115 g) ∈ (Algebra.adjoin ℂ (Set.range F')).map (w544918 g M).val :=
    Subalgebra.mem_map.2 ⟨a j, ha j, rfl⟩
  rwa [AlgHom.map_adjoin, ← Set.range_comp] at this

theorem w008956 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → w034115 g) (P : w034115 g),
      (∀ i, F i ∈ w544918 g M ∧ w912376 k (F i)) → 0 < k → P ∈ w544918 g M →
      w912376 (k * T) P → (∃ C : ℝ, ∀ x : w144373 g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
      IsIntegral (Algebra.adjoin ℂ (Set.range F)) P := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w813028 (w140021 M hM w646646 h4)⟩

end w439130.w611278
