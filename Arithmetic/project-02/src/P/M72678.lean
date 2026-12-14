import P.M23990
import P.M43668
import P.M10354

noncomputable section
namespace w439130.w285463.w733139
open v861911 w285463.v296206 NumberField Module Height

theorem w563317 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, w627267 F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    w931088 (((N : K) * s) • v440608 F m (KaehlerDifferential.D F K τ)) v := by
  intro W w573381
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W w573381
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, v383891.w494266]
  · rw [hD, smul_smul, v383891.w193802, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem w314090 {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have w595136 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have w790653 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport w595136
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v w573381 => Set.mem_biUnion ⟨v, rfl⟩ w573381
  constructor
  · refine (w790653.union hS).subset fun v w573381 => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply w573381
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← w092977 N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr w595136) ((map_ne_zero v).mpr (hα v))]
    · exact w790653.subset fun v w573381 h1 => w573381 (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v w573381 => hsub v fun h1 => w573381 (by beta_reduce; rw [h1, Real.log_one])

theorem w832948 : w997902 → w352120 := by
  intro G m k M N hm
  have gauge := G.w848558
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb w521530 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, w502759, w512847, hZc, w604799⟩ := w521530
  choose y w315501 w931535 w295416 using fun v : InfinitePlace E =>
    w604799 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' w347165 w270672 w491924 using fun v : FinitePlace E =>
    w604799 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, w347165 v, rfl⟩)
  have w595136 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := w314090 N N.pos (fun v => (y' v).2) (fun v => (w502759 _ (w347165 v)).2.2) hfin
  have w890153 := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨w502759 _ (w315501 v), fun σ hσ => ⟨Z, w512847, hZc, fun χ =>
      w295416 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have w681963 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact w681963⟩⟩)
    (fun v => ⟨w174363 G.w207791 (w502759 _ (w347165 v)) w595136, by
      rw [map_natCast]
      exact w563317 v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := w491924 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.w750394 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(w502759 _ (w315501 v)).2.2, by
      obtain ⟨j, hj⟩ := w931535 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(w502759 _ (w347165 v)).2.2, w270672 v⟩
  rw [f2] at w890153
  have s1 := mul_le_mul_of_nonneg_left w890153 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end w439130.w285463.w733139
