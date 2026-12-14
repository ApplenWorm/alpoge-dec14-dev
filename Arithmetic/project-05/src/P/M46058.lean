import P.M89450
import P.M01556
import P.M74813

section

open w403962.w732699
namespace w595962

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w131124 {z : Fin g → ℂ} :
    z ∈ v610481 Ω ↔ ∃ l, w635763 Ω (w099752 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      w635763 Ω (w099752 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [w635763, w099752, w903786, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, w573381⟩ => ⟨_, (e v).symm.trans w573381⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem w155487 (h : w021954 Ω) :
    Differentiable ℂ (w638621 2 Ω) :=
  differentiableOn_univ.1 (w377964 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem w802939 (h : w021954 Ω) :
    w100347 (w638621 2 Ω) (v610481 Ω) := by
  obtain ⟨P, hP⟩ := h.w643088
  have e : ∀ a,
    w638621 2 Ω (P a) = w244397
    (-((2 : ℕ) ^ 2 * (w903786 a.1 ⬝ᵥ w635763 Ω a))) • w456002 2 Ω a := fun a => by
    rw [h.w332979, smul_smul, ← w928827, neg_add_cancel,
      w922061, one_smul, hP]
  refine ⟨w155487 h, fun z => ?_, fun _ _ _ =>
    h.w909107, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (w232323 _) (h.w023966 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [w131124, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (w232323 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.w013624 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.w864661 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (w232323 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      w131124.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [w099752]

theorem w704435 (h : w021954 Ω) (a : w340506 (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ v779970 2 Ω ((2 : ℝ) • a) = c • w638621 2 Ω (w635763 Ω a) := by
  refine ⟨_, w232323 _, Eq.trans (funext fun b =>
    ?_) (h.w332979 2 a)⟩
  rw [w944069 h, w456002, Nat.cast_ofNat]

private theorem w199669 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v w573381 => by_contra fun v0 => hn v v0 w573381)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem w931664 (h : w021954 Ω) (a : w340506 (Fin g))
    (b : v892385 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * v761929 2 Ω a b (some i) = w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * w638621 2 Ω ((2 : ℂ)⁻¹ • w635763 Ω a) b +
        fderiv ℂ (w638621 2 Ω) ((2 : ℂ)⁻¹ • w635763 Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (w234976 h (a + w680086 b) i).const_mul
    (w244397 (w040172 (w680086 b) a))
  have d₂ := (w642243
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (w903786 a.1 ⬝ᵥ w635763 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (w012163 (w155487 h)
        ((2 : ℂ)⁻¹ • w635763 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [v761929, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • w635763 Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        w635763 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := w062911 h.1 a (w680086 b)
    simp only [w638621, w798998, id, mul_smul, e₁, ← tsum_mul_left, ← w928827]
    refine tsum_congr fun l => congrArg w244397 ?_
    rw [w268921 h.1 (a + w680086 b) fun i => l i,
      w196356 a (w680086 b)]
    simp only [w489543, Prod.fst_add, w897630, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, w903786]
    push_cast
    ring

theorem w157150 (g : ℕ) : v924004 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, w573381⟩ := w199669 (A := v761929 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • w635763 Ω a with hz
  set E : ℂ := w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a) with hE
  have w465394 : E ≠ 0 := w232323 _
  have hn : ∀ b, v761929 2 Ω a b none = E * w638621 2 Ω z b := fun b => by
    have e := congrFun (h.w332979 2 ((2 : ℝ)⁻¹ • a)) b
    rw [w456002, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← w944069 h,
      w731808, Prod.smul_fst,
      w985513] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * w638621 2 Ω z b) + ∑ i,
    v761929 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun w573381 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.w909107 (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ w465394 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (w638621 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, v761929 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * w638621 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * w931664 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, w277002⟩ := Function.ne_iff.1 ((w802939 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, w465394, show w638621 2 Ω z b ≠ 0 from w277002] using hb b
  · exact h2 i

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w284197 {N : ℕ} (h : w021954 Ω) (h' : w021954 Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : w071700 M Ω = κ • w071700 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v779970 N Ω (v422919 M l) = κ • v779970 N Ω' (v422919 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : w456002 M W 0 = w071700 M W :=
    funext fun b => by simp [w456002, w360844, w040172, w922061, w071700]
  have key := (h.w793725 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, w680086 b = (M : ℝ)⁻¹ • w099752 u :=
    ⟨(j : ℤ) • w881019 b, by
    rw [w881204, w896139, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : v422919 M l + w680086 b = (M : ℝ)⁻¹ • w099752 (l + u) := by
    rw [v422919, hu, ← smul_add, ← w340534]
  rw [Pi.smul_apply, w944069 h, w944069 h', w360844,
    w360844, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem w163248 {N n : ℕ} (h : w021954 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (v892385 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (v779970 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (v779970 N Ω (v422919 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    w111656 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem w227907 (h : w021954 Ω) {n : ℕ}
    {Q : MvPolynomial (v892385 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (v779970 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (w638621 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := w704435 h a
  simpa [hc, w310208 hQ, c₀] using k ((2 : ℝ) • a)

theorem w990149 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0)
    (hM : w586307 g ∣ M)
    (h : w021954 Ω') {κ : ℂ} (k : w071700 M z.Ω = κ • w071700 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ v610481 Ω' ↔ v ∈ v610481 z.Ω) ∧
      ∀ w, ∃ a : ℂ, w638621 2 z.Ω w = a • w638621 2 Ω' (T w) := by
  have w976298 := z.w499241
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * w748248 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have w118672 := w284197 w976298 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have w568087 : κ ≠ 0 := fun q => w971493 w976298 even_two two_ne_zero _ (by rw [w118672 0, q, zero_smul])
  have w755921 (l) :
    ∃ a, (2 : ℝ) • a = v422919 M l ∧ ∃ c : ℂ,
    w638621 2 z.Ω (w635763 z.Ω a) = c • w638621 2 Ω'
    (w635763 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := w704435 w976298 ((2 : ℝ)⁻¹ • v422919 M l)
    obtain ⟨c', -, hc'⟩ := w704435 h ((2 : ℝ)⁻¹ • v422919 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, v422919, w677266]⟩
    rw [mul_smul, mul_smul, ← hc', ← w118672, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    w375055 w602587 w692273 w111656 g 2 M L z even_two
    (w157150 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : v892385 (Fin g) 2) : MvPolynomial (v892385 (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := w163248 (n := d - 1) w976298 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := w755921 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := w755921 0
  have w305471 := (w802939 w976298).w732709
    (w802939 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, w227907 w976298 (hom b) (hρ b hb).1,
      w227907 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := v834990.w596874 w111656 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (v422919 M l)
          rw [w118672, w310208 (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ w568087)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := w704435 w976298 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, w310208 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (w802939 w976298).w226178 (w802939 h)
    ((w802939 w976298).w933115 (w802939 h) w305471) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : w635763 W 0 = 0 := by
        funext i
        simp [w635763, w903786, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem w637239 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0)
    (hM : w586307 g ∣ M)
    (h : w021954 Ω') {κ : ℂ} (k : w071700 M z.Ω = κ • w071700 M Ω') :
      w489685 (v610481 z.Ω) (v610481 Ω') :=
  (w990149 z M₀ hM h k).imp fun _ hT => hT.1

end w595962

end

section

open w403962.v050459 w403962.w732699
namespace w595962

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' w423454 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem w881394 (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem w518031 (M₀ : M ≠ 0) (w376869 : 8 ∣ M) (level : w586307 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : w644027 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        w489685 (v610481 z.Ω) (v610481 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // w021954 Ω})
    (b : v892385 (Fin g) M × v892385 (Fin g) M) :=
    w071700 M Ω.1 b.1 / w071700 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.w499241⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, w568087, e⟩ := z.w799957
    obtain ⟨l, a, o, r⟩ := w474886 z.i hd ((w747388 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ w568087,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (w971493 z.w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀ 0)
  replace hb : w071700 M z.Ω b ≠ 0 := fun q => hb (by
    rw [w944069 z.w499241, w360844, zero_add, show w498431 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine w637239 z M₀ level h.choose.2 (κ := w071700 M z.Ω b / w071700 M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end w595962

end
