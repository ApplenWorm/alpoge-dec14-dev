import P.M28303
import P.M05032
import P.M27063
import P.M79796
import P.M99317

set_option autoImplicit false

noncomputable section
namespace w810138.w052580
open w439130.w611278 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem w284027 : w883958 := by
  intro g
  obtain ⟨c, hc, h⟩ := w301335 g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (w998996 g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem w373397 : w315798 :=
  w492363 (w977331 w998996 w301335)

theorem w070533 (τ : w300491 g) {Δ : w300491 g} (hΔ : Δ.IsSymm) (s : ℂ) :
    w730529 τ (s • w503927 Δ) = τ + s • Δ := by
  have := w475054 hΔ
  rw [w708874] at this
  rw [w730529]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem w869048 (M : ℕ) {τ : w300491 g} (hτ : w137641 τ) (c : w935068 g M) :
    DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := w677155 g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem w595442 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem w609646 (i : w529675 g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => w814753 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ w499241 g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => w503927 (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [w503927, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [w503927, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => w667951 M (w730529 (Matrix.of τ₀) t) (v157470 i))
      (w503927 (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : w503927 (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [w503927]
    rw [this]; exact w869048 M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ w499241 g}, w814753 M (Matrix.of τ) i = v407895 i *
      w667951 M (w730529 (Matrix.of τ₀) (w503927 (Matrix.of τ - Matrix.of τ₀))) (v157470 i) := by
    intro τ hτ
    have := w070533 (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, w243383]
  exact ((h2.comp τ₀ h1).const_mul (v407895 i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem w272890 (h2 : 2 ∣ M) (γ : w467740 g) : ∃ (π : w529675 g M ≃ w529675 g M) (ζ : w529675 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ w102747 g M, T.map π.toEmbedding ∈ w102747 g M) ∧ ∀ τ ∈ w499241 g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, w814753 M (v089970 γ.1 τ) (π i) = s * ζ i * w814753 M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := w696101 w998996 g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(v157470.trans σ.symm).trans v157470.symm, fun i => v407895 (v157470.symm (σ.symm (v157470 i))) * ζ (σ.symm (v157470 i)) / v407895 i,
    fun i => by rw [div_pow, mul_pow, w145105, w145105, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (w935068 g M) | w699993 M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((w418897 T).1 (w052368.1 hT'))
    have e' : T.map ((v157470.trans σ.symm).trans v157470.symm).toEmbedding = T'.map v157470.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (v157470 c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact w052368.2 (w627563 T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (v157470 i))
      rw [σ.apply_symm_apply] at this
      have ho := w472814 i
      rw [w243383, w243383]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show v089970 γ.1 τ = w078386 γ.1 τ from rfl, this]
      field_simp

theorem w916053 (h4 : 4 ∣ M) (τ : w300491 g) (hτ : τ ∈ w499241 g) : ∃ T ∈ w102747 g M, ∏ i ∈ T, w814753 M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := w105417 g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, w052368.2 (w627563 T hT).1, ?_⟩
  rw [prod_eq, (w627563 T hT).2, w498016]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => w472814 i) h

theorem w149450 (w513829 : ∀ τ : w300491 g, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0) (τ : w300491 g)
    (hτ : τ ∈ w499241 g) (Δ : w300491 g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => w814753 M (τ + t • Δ) i) 0 = s * w814753 M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := w513829 τ hτ
  have key : ∀ c : w935068 g M, w667951 M τ c * -s +
      ∑ p, w424508 M τ c p * (2 * Real.pi * I * w503927 Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := v157470.surjective c
    have h1 := h i
    simp only [w243383, deriv_const_mul_field', ← w070533 τ hΔ] at h1
    rw [w595442 (w869048 M hτ (v157470 i))] at h1
    have h2 : ∀ p, w424508 M τ (v157470 i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => w667951 M (w730529 τ t) (v157470 i)) 0 (Pi.single p 1) := by
      intro p
      rw [w424508, div_mul_cancel₀ _ two_pi_I_ne_zero, ← w595442 (w869048 M hτ (v157470 i))]
      have : ∀ t : ℂ, w730529 τ (t • (Pi.single p 1 : w574215 g → ℂ)) = τ + t • w629181 p := by
        intro t
        simp [w730529, Pi.single_apply]
      simp only [this]
    have h3 : w503927 Δ = ∑ p, w503927 Δ p • (Pi.single p 1 : w574215 g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (w472814 i) ?_
    rw [mul_add, show ∑ p, w424508 M τ (v157470 i) p * (2 * Real.pi * I * w503927 Δ p) =
      ∑ p, w503927 Δ p * (w424508 M τ (v157470 i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have w573381 := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (w574215 g) => o.elim (-s) fun p => 2 * Real.pi * I * w503927 Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : w503927 Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun w573381 (some p))).resolve_left two_pi_I_ne_zero
  rw [← w475054 hΔ, h0]
  simp [w708874]

omit [NeZero M] in
theorem w809356 {γ : w467740 g} (h : γ ∈ w006465 g M) : ∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ.1 τ)) := by
  have hS := w893077 g
  have hM := w543235 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show v089970 (1 : w467740 g).1 τ = τ from w262558 g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (v089970 δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (v089970 γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show v089970 (γ * γ⁻¹).1 τ = v089970 γ.1 (v089970 γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show v089970 (1 : w467740 g).1 τ = τ from w262558 g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem w014916 : w393432 := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := w298868 g c hc
  obtain ⟨M₂, p₂, h₂⟩ := w373397 g
  obtain ⟨M₃, p₃, h₃⟩ := w376694 g
  obtain ⟨M₄, p₄, h₄⟩ := w877001 g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := w820846 g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have w485701 : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ w485701
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨w485701, w609646, fun T hT => w394781 (w052368.1 hT), w272890 d2, w916053 w485701, ?_, ?_, ?_, ?_,
    w149450 h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, w080042, w773159⟩ => ?_⟩
    obtain ⟨⟨c', w456038⟩, w475049, w303567⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), w080042, w773159⟩
    refine ⟨⟨v157470.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [w243383, norm_mul, w664587, one_mul, Equiv.apply_symm_apply]
    · rw [w243383, norm_mul, w664587, one_mul]; exact w475049 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => w664587 i, one_mul, w498016]
      exact w303567 _ ((w418897 T).1 (w052368.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (tow151962 x) (fun P w022361 => by
        show eval (tow151962 x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, w137746⟩ := v818778.w254252 (homogeneousComponent_isHomogeneous k P) (tow151962 (g := g) (M := M))
        refine (w137746 x).trans (hP k Q hQ fun τ hτ => (w137746 _).symm.trans ?_)
        show eval (tow151962 (w814753 M τ)) _ = 0
        rw [w498016]
        exact w747929 P _ (fun s => w022361 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (w418897 T).1 (w052368.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • w814753 M τ := w276592 (by rw [map_smul, w498016]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [w394781 (w052368.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, w977435⟩ := (w294847 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, w977435⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (w294847 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', w918091, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (w918091 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := w040287 w949397.w556755 g M τ c hM d2 hτ
    have w456038 := e1 0 c'
    have w475049 := e2 0 c
    rw [mulVec_zero] at w456038 w475049
    have w303567 : κ * w667951 M τ c' = h 0 * ε c' * w667951 M τ c' := by
      rw [← e] at w456038
      exact (congrFun w977435 c').symm.trans w456038
    have w824431 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn w303567, mul_div_cancel_left₀ _ (h0 0)]
    rw [w824431] at w475049
    exact w475049
  · intro γ hγ
    obtain ⟨τ, hτ, w559697⟩ := w962030 g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (v089970 γ.1 τ) hτ (w893077 g _ _ γ.2 hτ).2
      ((w294847 _ _).1 (w809356 hγ τ hτ))
    let d : w467740 g := ⟨δ, hδ⟩
    have hM' := w543235 g
    have hfix : w004090 (d⁻¹ * γ).1 τ = τ := by
      rw [show w004090 (d⁻¹ * γ).1 τ = w004090 d⁻¹.1 (v089970 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show w004090 (d⁻¹ * d).1 τ = w004090 d⁻¹.1 (w004090 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact w262558 g τ
    have w609581 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases w559697 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [w609581, h1, mul_one]; exact hcg
    · right; rw [w609581, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem w169941 : w006228 := w997839 w014916

theorem w244878 (hA : v191352) : w127222 := w822978 w014916 w284027 hA

end w810138.w052580
