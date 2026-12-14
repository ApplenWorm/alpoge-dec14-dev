import P.M23005
import P.M50873
import P.M18663
import P.M62836
import P.M13715
import P.M44222

set_option autoImplicit false

noncomputable section
namespace w228282.B
open w439130.w611278 Matrix Complex MvPolynomial w810138
open w810138.w052580 (v157470 v407895 tow151962)

variable {g M : ℕ}

theorem w942377 (τ : w300491 g) (x : w613553 g → ℝ) (z : Fin g → ℂ) :
    w326395 τ x z = ex (v799816 x ⬝ᵥ v452230 x / 2) * w909634 0 τ (fun j => -x (.inr j)) (v452230 x + z) := by
  rw [w326395, w909634, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = v722287 n - v799816 x := by
    funext j; simp [v722287, v799816, sub_eq_add_neg]
  rw [w223043, Multiset.map_zero, Multiset.prod_zero, one_mul, w745677, hu, w741193, ex, ex, ← exp_add]
  congr 1; ring

theorem w476058 [NeZero M] (τ : w300491 g) (c : w529675 g M) (z : Fin g → ℂ) :
    w326395 τ (fun i => ((c i : ℕ) : ℝ) / M) z = v407895 c * w304546 M τ z (v157470 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((v157470 c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases w052580.w920555 (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [w942377, e, w522821]
  congr 1
  · rw [v407895]
    congr 1
    simp only [dotProduct, v452230, v799816]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : v452230 (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((v157470 c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [v452230, add_comm]
    rw [hb]
    simp [w223043, w745677]

theorem w612496 [NeZero M] {τ : w300491 g} (hτ : τ.IsSymm) (y : w613553 g → ℝ) :
    tow151962 (v892529 M τ y) = ex (-(v799816 y ⬝ᵥ w391663 τ y) / 2) • w352600 M τ (w391663 τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := v157470.surjective c
  refine mul_left_cancel₀ (w052580.w472814 i) ?_
  rw [w052580.w495821, v892529, v255247 hτ, w476058, mul_left_comm]; rfl

theorem w148324 (hM : 0 < M) (h2 : 2 ∣ M) {τ : w300491 g} (hτ : w137641 τ) : ContDiff ℂ 1 (w352600 M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • w352600 M τ z + fderiv ℂ (w352600 M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => w250189 g M τ c hτ
  refine ⟨?_, fun z s v w573381 => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := w049857 g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : w574215 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, w730529, w352600] using this
  · have hl := Fintype.linearIndependent_iff.1 (w439130.w611278.w949397.w574557 g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← w573381]
        congr 1
        ext c
        have e1 : fderiv ℂ (w352600 M τ) z v c =
            fderiv ℂ (fun w => w304546 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => w304546 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] w935068 g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem w521877 (hF : w666576) (hM : 0 < M) (h2 : 2 ∣ M) {τ : w300491 g} (hτ : w137641 τ) (x : w935068 g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (w935068 g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (w352600 M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • w352600 M τ z := by
  classical
  obtain ⟨hs, w556729⟩ := w148324 hM h2 hτ
  obtain ⟨k, hrel⟩ := w052580.w131308 g M hM
  replace hrel := hrel τ hτ
  have w713276 := fun z => w949397.w556755 g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : w613553 g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      w352600 M τ z = κ • w352600 M τ (w391663 τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := w765152 hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : w613553 g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : w391663 τ y = w391663 τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • w905737 (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ w905737 fun j => -l (.inr j) := by
      have e1 : v452230 y = v452230 (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • w905737 fun j => l (.inl j) := by
        funext j; simp [v452230, w905737]; ring
      have e2 : v799816 y = v799816 (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • w905737 fun j => -l (.inr j) := by
        funext j; simp [v799816, w905737]; ring
      rw [w391663, w391663, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, w352600, w052580.w450118 hM hτ.1, w052580.w463226 hM hτ.1]; rfl⟩
  have w100591 : Continuous (w391663 τ) := by unfold w391663 v452230 v799816; fun_prop
  generalize w352600 M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (v818778.v439092 φ) := by unfold v818778.v439092; fun_prop
  have w005232 : IsClosed (Set.range (v818778.v439092 φ)) := by
    haveI : CompactSpace (Set.Icc (0 : w613553 g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := w935068 g M → ℂ)
      {p : (w935068 g M → ℂ) × Set.Icc (0 : w613553 g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (w391663 τ p.2) a * p.1 b = φ (w391663 τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [v818778.v439092, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (w713276 (w391663 τ y))
      exact ⟨(_, _), (v818778.w812103 ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (v818778.v439092 φ)) ↔ ∀ q, eval (v818778.v439092 φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (v818778.v439092 φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := v818778.w491489 Finset.univ (fun (b : Bool) w => eval (v818778.v439092 φ w) (cond b p q))
      (fun b => by
        have := (v818778.w247572 (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra w221876
        refine hc R w221876 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (w935068 g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (w935068 g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, w669257, w123851, w829812⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine w669257 (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := v818778.w523647 w123851 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [w829812, mul_zero] at this
      rw [← this]
      change eval (v818778.v439092 φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => w005232.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [v818778.v439092, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := v818778.v439092 φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨v818778.v439092 φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v w573381 => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using w573381
      obtain ⟨e1, e2⟩ := w556729 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        w052580.w747929 p _ (fun s => by simpa only [v818778.v439092] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem w146885 (hF : w666576) : w811979 := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := w612496 (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, w410163⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact w949397.w556755 g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (w714227 _))
  · have h1 := congrArg tow151962 w410163
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (w714227 _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := w321363 w949397.w756777
      w949397.w556755 g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (w714227 _)) hs) (w714227 _), h1⟩
    refine ⟨Sum.elim q (-p), w070628 hτ ?_⟩
    rw [h3, w707734]
    congr 1
    funext j
    simp [w391663, v452230, v799816, w778996, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, w556729⟩ := w148324 hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => w391663 τ y + t • w391663 τ η) (w391663 τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (w391663 τ η)).const_add (w391663 τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := w352600 M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (w391663 τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((v799816 y + t • v799816 η) ⬝ᵥ (w391663 τ y + t • w391663 τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((v799816 y + t • v799816 η) ⬝ᵥ (w391663 τ y + t • w391663 τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine w129677 hτ ((smul_eq_zero.1 (w556729 (w391663 τ y) (κ - s * ex (-(v799816 y ⬝ᵥ w391663 τ y) / 2))
      (ex (-(v799816 y ⬝ᵥ w391663 τ y) / 2) • w391663 τ η) (funext fun c => ?_)).2).resolve_left (w714227 _))
    obtain ⟨i, rfl⟩ := v157470.surjective c
    have w485701 := ((d3.mul (hasDerivAt_pi.1 d1 (v157470 i))).const_mul (v407895 i)).comp_ofReal (z := 0)
    have e1 : ∀ w, v892529 M τ w i = v407895 i * (ex (-(v799816 w ⬝ᵥ w391663 τ w) / 2) * w352600 M τ (w391663 τ w) (v157470 i)) :=
      fun w => by rw [← w052580.w495821 (v892529 M τ w), e]; rfl
    have w531433 := hd i
    simp only [e1, w552907, w533623, w707734, w308133] at w531433
    have w644158 := w531433.unique w485701
    simp only [Function.comp_apply, zero_smul, add_zero] at w644158
    refine mul_left_cancel₀ (w052580.w472814 i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -w644158
  · obtain ⟨s, z, h1⟩ := w521877 hF hM h2 hτ (tow151962 x) (fun h0 => hx (w052580.w276592 (by rw [h0, map_zero])))
      fun k P hP w573381 => by
        obtain ⟨Q, hQ, w137746⟩ := v818778.w254252 hP (tow151962 (g := g) (M := M))
        refine (w137746 x).trans (h k Q hQ fun y => (w137746 _).symm.trans ?_)
        show eval (tow151962 (v892529 M τ y)) P = 0
        rw [e, v818778.w523647 hP, w573381, mul_zero]
    obtain ⟨y, rfl⟩ := w765152 hτ z
    have h3 : x = (s / ex (-(v799816 y ⬝ᵥ w391663 τ y) / 2)) • v892529 M τ y :=
      w052580.w276592 (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (w714227 _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end w228282.B
