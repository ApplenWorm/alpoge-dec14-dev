module
public import P.M99757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology w044864

private theorem w319806 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    τ ∈ w069772 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    exact Matrix.map_add _ Complex.add_im _ _
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem w488095 (w967377 : w895087) (w394933 : w994056)
    {g M : ℕ} (G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ) :
    w296404 (fun τ => aeval (w167748 M τ) G) ∧
      ContinuousOn (fun τ => aeval (w167748 M τ) G) (w069772 g) :=
  w394933 g _ (fun s τ => w167748 M τ s) (by
    rintro (c | f)
    · exact (w967377 g M).1 c
    · exact (w967377 g M).2 f) G

private theorem w833818 (hSI : w095048) (w967377 : w895087)
    (w394933 : w994056) {g M : ℕ}
    (P Q : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ)
    (hP : ∃ τ, w137641 τ ∧ aeval (w167748 M τ) P ≠ 0)
    (hPQ : ∀ τ, w137641 τ →
      aeval (w167748 M τ) P * aeval (w167748 M τ) Q = 0) :
    ∀ τ, w137641 τ → aeval (w167748 M τ) Q = 0 := by
  obtain ⟨τ₀, w242663, hP₀⟩ := hP
  have hcont : ContinuousWithinAt (fun τ => aeval (w167748 M τ) P) {τ | w137641 τ} τ₀ :=
    ((w488095 w967377 w394933 P).2.mono fun τ hτ => w319806 hτ) τ₀ w242663
  have w713276 : ∀ᶠ τ in 𝓝[{τ | w137641 τ}] τ₀, aeval (w167748 M τ) P ≠ 0 :=
    Filter.Tendsto.eventually_ne hcont hP₀
  refine hSI g _ (w488095 w967377 w394933 Q).1 τ₀ w242663 ?_
  filter_upwards [w713276, self_mem_nhdsWithin] with τ h1 h2
  exact (mul_eq_zero.1 (hPQ τ h2)).resolve_left h1

private theorem w307963 (hJB : w793265) (w398811 : w738488)
    (hBI : w287867) (hSI : w095048) (w967377 : w895087)
    (w394933 : w994056) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
      ∃ Q : Polynomial (MvPolynomial (w935068 g M) ℂ), Q.Monic ∧
        ∀ τ, w137641 τ →
          (Q.map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) =
            0 := by
  obtain ⟨M₁, hM₁, hB⟩ := hJB g
  obtain ⟨M₂, hM₂, hI⟩ := w398811 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂, fun M hM hdvd f => ?_⟩
  obtain ⟨K, hK⟩ := hB M hM ((Nat.dvd_lcm_left _ _).trans hdvd)
  obtain ⟨h, ⟨τ₁, hτ₁, hh⟩, w102701⟩ := hI M hM ((Nat.dvd_lcm_right _ _).trans hdvd)
  let F : w935068 g M ⊕ Frame g M → {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} → ℂ :=
    fun s τ => w167748 M τ.1 s
  let ev := aeval (R := ℂ) F
  have w000881 : ∀ G τ, ev G τ = aeval (w167748 M τ.1) G := by
    intro G τ
    show Pi.evalAlgHom ℂ (fun _ => ℂ) τ (aeval F G) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have : Nonempty {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} := ⟨⟨τ₁, hτ₁⟩⟩
  have : NoZeroDivisors ev.range := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨P, hP⟩ := (AlgHom.mem_range ev).1 a.2
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range ev).1 b.2
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : ∀ τ : {τ // w137641 τ}, a.1 τ * b.1 τ = 0 := fun τ =>
      congrArg (fun x : ev.range => x.1 τ) hab
    have hP0 : ∃ τ, w137641 τ ∧ aeval (w167748 M τ) P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply ha
      apply Subtype.ext
      funext τ
      show a.1 τ = 0
      rw [← hP, w000881]
      exact hc τ.1 τ.2
    have w307765 := w833818 hSI w967377 w394933 P Q hP0 fun τ hτ => by
      rw [← w000881 P ⟨τ, hτ⟩, ← w000881 Q ⟨τ, hτ⟩, hP, hQ]
      exact hab' ⟨τ, hτ⟩
    apply Subtype.ext
    funext τ
    show b.1 τ = 0
    rw [← hQ, w000881]
    exact w307765 τ.1 τ.2
  have : IsDomain ev.range := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  let ρ := ev.rangeRestrict
  let e := Fintype.equivFin (w935068 g M)
  let s : Fin (Fintype.card (w935068 g M)) → ev.range :=
    fun j => ρ (X (Sum.inl (e.symm j)))
  have hρ : ∀ G τ, (ρ G).1 τ = aeval (w167748 M τ.1) G := fun G τ => w000881 G τ
  have w767044 : ρ h ≠ 0 := by
    intro h0
    apply hh
    have := congrArg (fun x : ev.range => x.1 ⟨τ₁, hτ₁⟩) h0
    simp only [hρ] at this
    rw [← coe_aeval_eq_eval]
    exact this
  have hbound : ∀ φ : ev.range →ₐ[ℂ] ℂ, φ (ρ h) ≠ 0 →
      ‖φ (ρ (X (Sum.inr f)))‖ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ w277345 g := by
    intro φ w362033
    let x : w935068 g M ⊕ Frame g M → ℂ := fun i => φ (ρ (X i))
    have hφ : ∀ G, φ (ρ G) = eval x G := by
      intro G
      have hc : φ.comp ρ = aeval x := MvPolynomial.algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, x]
      rw [← coe_aeval_eq_eval, ← hc]
      rfl
    have hrel : ∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
        (∀ τ, w137641 τ → eval (w167748 M τ) G = 0) → eval x G = 0 := by
      intro G hG
      have : ρ G = 0 := by
        apply Subtype.ext
        funext τ
        show (ρ G).1 τ = 0
        rw [hρ]
        exact hG τ.1 τ.2
      rw [← hφ, this, map_zero]
    obtain ⟨τ, hτ, t, hx⟩ := w102701 x hrel (by rwa [← hφ])
    obtain ⟨c, hc⟩ := hK τ hτ f
    have hr : φ (ρ (X (Sum.inr f))) = t ^ w277345 g * w593078 M τ f := by
      rw [hφ, eval_X, hx]
      rfl
    have w890153 : φ (s (e c)) = t * w667951 M τ c := by
      show φ (ρ (X (Sum.inl (e.symm (e c))))) = _
      rw [hφ, eval_X, hx, Equiv.symm_apply_apply]
      rfl
    have hle : ‖φ (s (e c))‖ ≤ 1 + ∑ j, ‖φ (s j)‖ := by
      have := Finset.single_le_sum (f := fun j => ‖φ (s j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (e c))
      linarith
    have w880090 : ‖w593078 M τ f‖ ≤ |K| * ‖w667951 M τ c‖ ^ w277345 g :=
      hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    calc ‖φ (ρ (X (Sum.inr f)))‖ = ‖t‖ ^ w277345 g * ‖w593078 M τ f‖ := by
          rw [hr, norm_mul, norm_pow]
      _ ≤ ‖t‖ ^ w277345 g * (|K| * ‖w667951 M τ c‖ ^ w277345 g) :=
          mul_le_mul_of_nonneg_left w880090 (by positivity)
      _ = |K| * ‖φ (s (e c))‖ ^ w277345 g := by
          rw [w890153, norm_mul, mul_pow]
          ring
      _ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ w277345 g :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (abs_nonneg K)
  have hint := hBI ev.range _ (w277345 g) s (ρ (X (Sum.inr f))) (ρ h) |K| w767044 hbound
  rw [Algebra.adjoin_range_eq_range_aeval] at hint
  obtain ⟨p, w527694, hp⟩ := hint
  have hlift : p ∈ Polynomial.lifts (aeval s).rangeRestrict.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => (aeval s).rangeRestrict_surjective (p.coeff n)
  obtain ⟨q, w157193, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift w527694
  have w190203 : q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f))) = 0 := by
    rw [← w157193, Polynomial.eval₂_map] at hp
    exact hp
  refine ⟨q.map (rename e.symm).toRingHom, hqm.map _, fun τ hτ => ?_⟩
  let w413259 : ev.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨τ, hτ⟩).comp ev.range.val
  have hcomp : (aeval (R := ℂ) (w667951 M τ)).comp (rename e.symm) = w413259.comp (aeval s) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact ((hρ (X (Sum.inl (e.symm j))) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
  calc ((q.map (rename e.symm).toRingHom).map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval
        (w593078 M τ f)
      = q.eval₂ (((aeval (R := ℂ) (w667951 M τ)).comp (rename e.symm)).toRingHom)
          (w593078 M τ f) := by
        rw [Polynomial.map_map, Polynomial.eval_map]
        rfl
    _ = q.eval₂ (w413259.toRingHom.comp (aeval s : _ →ₐ[ℂ] ev.range).toRingHom)
          (w413259 (ρ (X (Sum.inr f)))) := by
        rw [hcomp]
        congr 1
        exact ((hρ (X (Sum.inr f)) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
    _ = w413259.toRingHom (q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f)))) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [w190203, map_zero]


private def w005527 {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ G.support, monomial d (ℓ (G.coeff d))

private theorem w491600 {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (w005527 ℓ G).coeff d = ℓ (G.coeff d) := by
  classical
  rw [w005527, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private def w569373 {ι : Type} (ℓ : ℂ →+ ℂ) : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ where
  toFun := w005527 ℓ
  map_zero' := by ext d; simp [w491600]
  map_add' G H := by ext d; simp [w491600]

private theorem w350499 {ι : Type} (ℓ : ℂ →+ ℂ) (u : ι →₀ ℕ) (a : ℂ) :
    w569373 ℓ (monomial u a) = monomial u (ℓ a) := by
  classical
  ext d
  simp only [w569373, AddMonoidHom.coe_mk, ZeroHom.coe_mk, w491600]
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem w192474 {ι κ : Type} (ℓ : ℂ →+ ℂ) (p : MvPolynomial ι ℂ)
    (b : κ) (i : ℕ) :
    w569373 ℓ (rename (Sum.inl : ι → ι ⊕ κ) p * X (Sum.inr b) ^ i) =
      rename Sum.inl (w569373 ℓ p) * X (Sum.inr b) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      w350499]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private theorem w280046 (φ : ℂ →ₗ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ)
    (c r : ℂ) (hr : r ∈ algebraicClosure ℚ ℂ) :
    ((φ (c * r) : algebraicClosure ℚ ℂ) : ℂ) = r * (φ c : ℂ) := by
  have h : c * r = (⟨r, hr⟩ : algebraicClosure ℚ ℂ) • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul, smul_eq_mul]
  rfl

private theorem w909528 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (Q : Polynomial (MvPolynomial (w935068 g M) ℂ)) :
    aeval (w167748 M τ) (Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f))) =
      (Q.map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (w167748 M τ)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp [w167748]
    · simp [w167748]
  · simp [w167748]

private theorem w770017 (hRA : w560408) {g M : ℕ} (hM : 0 < M)
    (f : Frame g M) (Q : Polynomial (MvPolynomial (w935068 g M) ℂ)) (hQ : Q.Monic)
    (w573381 : ∀ τ, w137641 τ →
      (Q.map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0) :
    ∃ Q' : Polynomial (MvPolynomial (w935068 g M) ℂ), Q'.Monic ∧
      (∀ i d, IsAlgebraic ℚ ((Q'.coeff i).coeff d)) ∧
      ∀ τ, w137641 τ →
        (Q'.map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (algebraicClosure ℚ ℂ) ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let ℓ : ℂ →+ ℂ :=
    { toFun := fun z => ((φ z : algebraicClosure ℚ ℂ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hℓ : ∀ z, ℓ z = ((φ z : algebraicClosure ℚ ℂ) : ℂ) := fun _ => rfl
  have w848464 : ℓ 1 = 1 := by rw [hℓ, hφ1]; rfl
  set G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ :=
    Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) with w281082
  have hG : ∀ τ, w137641 τ → aeval (w167748 M τ) G = 0 := fun τ hτ => by
    rw [w281082, w909528]; exact w573381 τ hτ
  have key : ∀ x ∈ Submodule.span ℂ {G' : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ |
      (∀ τ, w137641 τ → aeval (w167748 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}, ∀ c : ℂ, ∀ τ, w137641 τ →
      aeval (w167748 M τ) (w569373 ℓ (c • x)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c τ hτ
      have hx' : w569373 ℓ (c • x) = ℓ c • x := by
        ext d
        simp only [w569373, AddMonoidHom.coe_mk, ZeroHom.coe_mk, w491600,
          coeff_smul, smul_eq_mul, hℓ]
        rw [w280046 φ c _ (mem_algebraicClosure_iff.mpr (hx.2 d)), mul_comm]
      rw [hx', map_smul, hx.1 τ hτ, smul_zero]
    | zero => intro c τ hτ; simp
    | add x y _ _ hx hy =>
      intro c τ hτ
      rw [smul_add, map_add, map_add, hx c τ hτ, hy c τ hτ, add_zero]
    | smul a x _ hx =>
      intro c τ hτ
      rw [smul_smul]
      exact hx _ τ hτ
  set n := Q.natDegree
  let Q' : Polynomial (MvPolynomial (w935068 g M) ℂ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (w569373 ℓ (Q.coeff i))
  have hcoeff : ∀ j, Q'.coeff j = w569373 ℓ (Q.coeff j) := by
    intro j
    simp only [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
  have w795580 : Q'.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have w313712 : w569373 ℓ (1 : MvPolynomial (w935068 g M) ℂ) = 1 := by
    rw [← C_1, ← monomial_zero', w350499, w848464]
  have hmonic : Q'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n w795580
      (by rw [hcoeff, hQ.coeff_natDegree, w313712])
  refine ⟨Q', hmonic, fun i d => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff]
    simp only [w569373, AddMonoidHom.coe_mk, ZeroHom.coe_mk, w491600, hℓ]
    exact mem_algebraicClosure_iff.mp (SetLike.coe_mem _)
  · rw [← w909528]
    have hsum : Q'.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) = w569373 ℓ G := by
      rw [w281082, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le w795580),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [w192474, hcoeff]
    rw [hsum]
    simpa using key G (hRA g M hM G hG) 1 τ hτ


private theorem w911895 {Y ι : Type} (θ : ι → Y → ℂ)
    (p : MvPolynomial ι ℂ) (halg : ∀ d, IsAlgebraic ℚ (p.coeff d)) :
    IsIntegral (aeval (R := ℚ) θ).range (aeval (R := ℂ) θ p) := by
  have hθ : ∀ i, IsIntegral (aeval (R := ℚ) θ).range (θ i) := fun i =>
    (isIntegral_algebraMap (R := (aeval (R := ℚ) θ).range)
      (x := (⟨θ i, ⟨X i, aeval_X _ _⟩⟩ : (aeval (R := ℚ) θ).range)))
  have hc : ∀ c : ℂ, IsAlgebraic ℚ c →
      IsIntegral (aeval (R := ℚ) θ).range (algebraMap ℂ (Y → ℂ) c) := by
    intro c hc
    have h1 : IsIntegral ℚ (algebraMap ℂ (Y → ℂ) c) :=
      (hc.isIntegral).map ((Algebra.ofId ℂ (Y → ℂ)).restrictScalars ℚ)
    exact h1.tower_top
  rw [p.as_sum, map_sum]
  refine IsIntegral.sum _ fun d _ => ?_
  rw [aeval_monomial]
  refine (hc _ (halg d)).mul ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun i _ => (hθ i).pow _

private theorem w923228 {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (Q : Polynomial (MvPolynomial ι ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0) :
    IsIntegral (aeval (R := ℚ) θ).range w := by
  set R₀ := (aeval (R := ℚ) θ).range
  set I := integralClosure R₀ (Y → ℂ)
  have hlift : Q.map (aeval (R := ℂ) θ).toRingHom ∈ Polynomial.lifts (algebraMap I (Y → ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, w911895 θ _ (halg n)⟩, rfl⟩
  obtain ⟨p, w187270, -, w527694⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hQ.map _)
  have hI : IsIntegral I w := ⟨p, w527694, by rw [← Polynomial.eval_map, w187270, hw]⟩
  exact isIntegral_trans w hI

private theorem w920119 {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (hw : IsIntegral (aeval (R := ℚ) θ).range w) :
    ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
      q.eval₂ (aeval (R := ℚ) θ).toRingHom w = 0 := by
  obtain ⟨p, w527694, w683248⟩ := hw
  have hsurj : Function.Surjective (aeval (R := ℚ) θ).rangeRestrict.toRingHom :=
    AlgHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts (aeval (R := ℚ) θ).rangeRestrict.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hsurj _
  obtain ⟨q, w157193, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift w527694
  refine ⟨q, hqm, ?_⟩
  rw [← w157193, Polynomial.eval₂_map] at w683248
  exact w683248

private theorem w538660 {g M : ℕ} (f : Frame g M)
    (Q : Polynomial (MvPolynomial (w935068 g M) ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (w573381 : ∀ τ, w137641 τ →
      (Q.map (aeval (R := ℂ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0) :
    ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      ∀ τ, w137641 τ →
        (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0 := by
  set θ : w935068 g M → {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} → ℂ :=
    fun c τ => w667951 M τ.1 c
  set w : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} → ℂ := fun τ => w593078 M τ.1 f
  have hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0 := by
    funext τ
    have h := w573381 τ.1 τ.2
    rw [Polynomial.eval_map] at h ⊢
    rw [Pi.zero_apply, ← h]
    have := Polynomial.hom_eval₂ Q (aeval (R := ℂ) θ).toRingHom
      (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} => ℂ) τ) w
    refine this.trans ?_
    congr 1
    have hc := MvPolynomial.comp_aeval (R := ℂ) θ (Pi.evalAlgHom ℂ
      (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} => ℂ) τ)
    exact congrArg AlgHom.toRingHom hc
  obtain ⟨q, hqm, hq⟩ := w920119 θ w
    (w923228 θ w Q hQ halg hw)
  refine ⟨q, hqm, fun τ hτ => ?_⟩
  have h := congrFun hq ⟨τ, hτ⟩
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (aeval (R := ℚ) θ).toRingHom
    (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} => ℂ) ⟨τ, hτ⟩) w
  rw [Pi.zero_apply] at h
  rw [← h]
  refine (this.trans ?_).symm
  congr 1
  have hc := MvPolynomial.comp_aeval (R := ℚ) θ (Pi.evalAlgHom ℚ
    (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} => ℂ) ⟨τ, hτ⟩)
  exact congrArg AlgHom.toRingHom hc


private lemma w047197 {g M : ℕ} (f : Frame g M)
    (a : w935068 g M →₀ ℕ) (i : ℕ) :
    Finsupp.weight (w098135 g M)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) =
      a.degree + w277345 g * i := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [w098135, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, mul_comm]

private lemma w530971 {g M : ℕ} (f : Frame g M)
    (p : MvPolynomial (w935068 g M) ℚ) {i m : ℕ} (hi : w277345 g * i ≤ m) :
    weightedHomogeneousComponent (w098135 g M) m
        (rename Sum.inl p * X (Sum.inr f) ^ i) =
      rename Sum.inl (homogeneousComponent (m - w277345 g * i) p) * X (Sum.inr f) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hw := w047197 f a i
    have hL : IsWeightedHomogeneous (w098135 g M)
        (monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) c)
        (a.degree + w277345 g * i) := isWeightedHomogeneous_monomial _ _ _ hw
    have hR : IsHomogeneous (monomial a c) a.degree :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    by_cases h : a.degree = m - w277345 g * i
    · have hm : a.degree + w277345 g * i = m := by omega
      rw [← h, homogeneousComponent_eq_self hR, rename_monomial, monomial_mul_monomial, mul_one]
      conv_lhs => rw [← hm]
      rw [hL.weightedHomogeneousComponent_same]
    · rw [hL.weightedHomogeneousComponent_ne _ (by omega), homogeneousComponent_of_mem hR]
      simp [Ne.symm h]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private lemma w182223 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ R) :
    map φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent w m (map φ p) := by
  classical
  ext d
  simp only [coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma w762012 {g M : ℕ} (f : Frame g M)
    (q : Polynomial (MvPolynomial (w935068 g M) ℚ)) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aeval (R := ℚ) (w167748 M τ)
        (q.eval₂ (rename (R := ℚ)
          (Sum.inl : w935068 g M → w935068 g M ⊕ Frame g M)).toRingHom
          (X (Sum.inr f))) =
      (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (R := ℚ) (w167748 M τ)).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp
    · simp [w167748]
  · simp [w167748]

private theorem w915965 (w328628 : w014670) {g M : ℕ} (hg : 1 ≤ g) (h2 : 2 ∣ M)
    (hM : 0 < M) (f : Frame g M) (q : Polynomial (MvPolynomial (w935068 g M) ℚ))
    (hq : q.Monic)
    (w573381 : ∀ τ, w137641 τ →
      (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0) :
    ∃ q' : Polynomial (MvPolynomial (w935068 g M) ℚ), q'.Monic ∧
      (∀ i, (q'.coeff i).IsHomogeneous (w277345 g * (q'.natDegree - i))) ∧
      ∀ τ, w137641 τ →
        (q'.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0 := by
  set n := q.natDegree with hn
  set k := w277345 g
  set q' : Polynomial (MvPolynomial (w935068 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (homogeneousComponent (k * (n - i)) (q.coeff i))
  have hcoeff : ∀ i, q'.coeff i = homogeneousComponent (k * (n - i)) (q.coeff i) := by
    intro i
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hn1 : q'.coeff n = 1 := by
    rw [hcoeff, Nat.sub_self, mul_zero, homogeneousComponent_zero, hn, hq.coeff_natDegree]
    simp
  have w795580 : q'.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
  have w295639 : q'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n w795580 hn1
  have w083233 : q'.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero w795580 (by rw [hn1]; exact one_ne_zero)
  refine ⟨q', w295639, fun i => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff, w083233]
    exact homogeneousComponent_isHomogeneous _ _
  set ι := (rename (R := ℚ)
    (Sum.inl : w935068 g M → w935068 g M ⊕ Frame g M)).toRingHom
  have hcomp : weightedHomogeneousComponent (w098135 g M) (k * n)
      (q.eval₂ ι (X (Sum.inr f))) = q'.eval₂ ι (X (Sum.inr f)) := by
    rw [Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range' ι (n := n + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have w660186 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [w530971 f _ (Nat.mul_le_mul_left k w660186), hcoeff,
      mul_tsub]
  rw [← w762012, ← hcomp, ← aeval_map_algebraMap (A := ℂ),
    w182223]
  refine w328628 g M hg h2 hM _ (fun τ' hτ' => ?_) _ τ hτ
  rw [aeval_map_algebraMap, w762012]
  exact w573381 τ' hτ'

theorem w274376 : w101961 := by
  intro hJB w398811 hBI w328628 hRA hSI w967377 w394933 g hg
  obtain ⟨M₁, hM₁, h⟩ := w307963 hJB w398811 hBI hSI w967377 w394933 g
  refine ⟨Nat.lcm M₁ 2, Nat.lcm_pos hM₁ two_pos, fun M hM hdvd f => ?_⟩
  obtain ⟨Q, hQ, w573381⟩ := h M hM ((Nat.dvd_lcm_left _ _).trans hdvd) f
  obtain ⟨Q', hQ', halg, hv'⟩ := w770017 hRA hM f Q hQ w573381
  obtain ⟨q, hq, w008990⟩ := w538660 f Q' hQ' halg hv'
  exact w915965 w328628 (by omega) ((Nat.dvd_lcm_right _ _).trans hdvd) hM f q hq w008990

end w439130.w611278
