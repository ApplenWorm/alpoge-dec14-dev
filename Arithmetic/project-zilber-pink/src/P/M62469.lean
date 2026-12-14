import P.M39542
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open w810138.w527224.w497977 MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}
theorem w649117 (hC : w468798.w980996) (w266215 : w468798.w490032) (hc : w925139 h S Γ) (hS : IsConnected S) : IsDomain (w964983 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (w964983 S) := (w588466 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (w964983 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, w772004⟩ := a.2
    obtain ⟨G', hG, w659517⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => w134004 fun q => (w659517 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (w134004 fun p => (w772004 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, w747348, w583709⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := w583709 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((w747348 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => w468274 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := w177209 γ) (f := fun w => (s w).1)
        ((w266215 G _).2 γ ((hc.mem _ ((w747348 s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, w468274 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.w050415 γ hγ _ ((w747348 s hs').2 w h1)
    have := congrArg (w588466 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (w659517 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((w772004 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem w085810 (hC : w468798.w980996) (hc : w925139 h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → w964983 S)
    (hF : ∀ p : S, ∃ i, w588466 p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, w747348, w583709⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := w583709 _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := w747348 s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have w807418 := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := w807418.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, w134004 fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : w611616 g r M m} {c₀ : w529675 g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {w275744 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (w467740 (w354531 g r))}
  {ρ : Bool → Γ →* w467740 (g + r)}
theorem w218752 (w183395 : w666576) (hP1 : F.w047994) (w266215 : w468798.w490032) (w222759 : w363719) (w747348 : w971503) (hA : w360912) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ w377109 T) (w511153 : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (G : w892023 g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, w720778 l a → T 0 ^ e * G.U l a ∈ w377109 T ∧ T 0 ^ e * G.U' l a ∈ w377109 T)
    (root : ∀ k, G.j (G.ζ l k) = w977481 (2 * l) k) (w217862 : ∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w265173 G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[v436134 T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, w265173 G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := w651982 lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : v574918 (g + r) // w720778 l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → v996760 (w354531 g r) (Fin m) → Fin m ⊕ Bool × {a : v574918 (g + r) // w720778 l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * w204465 l c₀ (w210497 k.1 q.1) k.2
  have hx : ∀ k, x k ∈ w377109 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → v460876 (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have w394419 : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (w468274 γ.1 p.2) = f w (w468274 δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, w468274]
    · have hq := w511153.w321856.w511153.w050415 δ.1 δ.2 p hp
      have hp' := w418002 w511153 b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (w511153.st b _).1 (w549791 w511153 b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact w601351 (congrFun e' b))
      have h3 := w014189 w266215 w511153 (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * w204465 l c₀ (w210497 b (w468274 γ.1 p.2).1) a = w ^ e * w204465 l c₀ (w210497 b (w468274 δ.1 p.2).1) a
      rw [h3, w023782 w266215 w222759 w511153 (γ * δ⁻¹) hq b, h2]
  have w000881 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (w965520 (v132272 w275744))) =
      eval (w364621 w) (w965520 (v132272 w275744)) := fun w => eval_rename _ _ _
  have w351557 : ∀ w : Option (Fin n) → ℂ, w364621 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (w744098.2 fun _ => rfl).symm
  let φ' : w377109 T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (w377109 T).subtype
  have w573381 : ∀ a ∈ w377109 T, val φ' a = G.j (s a) := fun a ha => w250134.w273828 φ' ha
  obtain ⟨q, hq, e'⟩ := w872861 w183395 hP1 x hx G.j (rename (finSuccEquiv n).symm (w965520 (v132272 w275744)))
    {a | ∃ q, (w364621 a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := w511153.w321856.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [w351557], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [w000881]; exact (w511153.w321856.w511153.mem _ hq).1)
    (fun w579066 h0 => by
      rw [w000881] at h0
      obtain ⟨r', hr, 𝓑, w277002, w887293, w583709⟩ := w511153.w321856.w511153.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (w468274 (Function.invFun cls c).1 (t (w364621 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ w277002, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (w887293 t ht).2 (w364621 w) (w409273 hr hw)
        have hm' := fun w hw => w511153.w321856.w511153.w050415 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (w364621 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (w364621 w)) w :=
          ((w887293 t ht).1 _ (w409273 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => w177209 (Function.invFun cls c).1 (t (w364621 w)).1) w :=
          DifferentiableAt.comp (g := w177209 (Function.invFun cls c).1) (f := fun w => (t (w364621 w)).1) w
            ((w266215 _ _).2 _ ((w511153.w321856.w511153.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => w204465 l c₀ (w210497 b (w177209 (Function.invFun cls c).1 (t (w364621 w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => w204465 l c₀ (w210497 b v) a)
              (f := fun w => w177209 (Function.invFun cls c).1 (t (w364621 w)).1) w
              (w264425 w747348 b (w418002 w511153 b (hm' w hw)).1 (w418002 w511153 b (hm' w hw)).2.1 l a).differentiableAt d2
          have w485701 : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, w468274]
          exact w485701.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := w583709 _ hq (w409273 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = w468274 γ (t (w364621 a.1)) from e']
        exact w394419 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (w364621 a.1, t (w364621 a.1)) ((w887293 t ht).2 _ (w409273 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, w780697, -, u4⟩, hφ⟩ := w217862 _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (w744098.1 (rfl : w364621 a.1 = w364621 a.1) i).trans (w744098.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [w780697 i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [w573381 b (w498144 hb), hs b hb])
    (by
      have e1 : (eval (w364621 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (w059768 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w364621, w059768, w573381 _ (w250134.w113124 T i), w250134.w521144]
      rw [w000881]
      have w632629 : w275744 ≠ 0 := fun w632629 => w511153.nd (by rw [w632629]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) w632629 ?_
      refine w250134.w297603 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * w275744)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact w896293 (by omega) k)
  have e0 := w573381 _ (w250134.w113124 T 0)
  refine ⟨_, hq, congrArg w364621 (funext fun i => w573381 _ (w250134.w113124 T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (w573381 _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (w573381 _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (w573381 _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem w820958 (hC : w468798.w980996) (w266215 : w468798.w490032) (hE : w250134.w745613) (w183395 : w666576) (hP1 : F.w047994) (w222759 : w363719) (w747348 : w971503) (hA : w360912)
    (hi : w481271) : w284500 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y w275744 𝒮 Γ ρ D w511153 p₀ hp₀ hind
  classical
  haveI := w649117 hC w266215 w511153.w321856.w511153 w511153.w321856.conn
  have hT := D.mod.basis
  have hξ := w054908 D
  obtain ⟨e₀, he₀⟩ := w725043 hi lw D w511153
  let W : Fin (n + 1) → w964983 𝒮 := fun i => w333193 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let w500984 : MvPolynomial (Fin (n + 1)) ℚ →+* w964983 𝒮 := eval₂Hom ((w220534 𝒮).comp (algebraMap ℚ ℂ)) W
  have w462557 : ∀ p : 𝒮, (w588466 p).comp w500984 = w482091 fun i => p.1.1 (finSuccEquiv n i) := fun p => v849161 fun i => by
    rw [w146092, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : w964983 𝒮, (∀ p : 𝒮, w588466 p b ∈ w377109 p.1.1) → w500984.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := w085810 hC w511153.w321856.w511153 w511153.w321856.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ w500984 b) fun p => by
        obtain ⟨P, h1, h2⟩ := w021587.1 (w250134.w160371.2 fun O h1 h2 => w250134.w160371.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : w588466 p b ∈ w377109 fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, w462557, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have w990987 : ∀ i, w500984.IsIntegralElem (W i) := fun i => int _ fun p => w250134.w113124 p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → w500984.IsIntegralElem (w220534 𝒮 z) := fun z hz => int _ fun _ => w498144 hz
  let w532075 : Fin m → w964983 𝒮 := fun i => w333193 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, w500984.IsIntegralElem (w532075 i) := fun i => int _ fun p => (w764637 D w511153 p.2).2.1 i
  let U : Bool → ℕ → v574918 (g + r) → w964983 𝒮 := fun b L a => w333193 (fun p => w204465 L c₀ (w210497 b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => w204465 L c₀ (w210497 b v) a) (f := fun p : TM g r n m => p.2.1)
      (w264425 w747348 b (w418002 w511153 b hp).1 (w418002 w511153 b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have w094317 : ∀ b L a E (p : 𝒮), w588466 p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * w204465 L c₀ (w210497 b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : v574918 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      w500984.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [w094317, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨w552858, φ₀, e1, e2⟩ := w511153.w715738 p₀ hp₀
  have w105903 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := w599980 hT φ₀ (by rw [funext (w744098.1 e1)]; exact w105903)
  have w415066 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (w250134.w113124 T i)).trans (w744098.1 e1 i)
  have w329916 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := w770869 hE hT.1 w500984 (w588466 ⟨p₀, hp₀⟩) j (by
    rw [w462557]; exact v849161 fun i => by rw [w146092, RingHom.comp_apply, w146092, w415066])
  have w579066 : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact w825271 w511153 hp₀
  have w880811 : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ w377109 T ∧ j z = w977481 (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (w896293 (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have w746138 : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = w204465 L c₀ (w210497 b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, w094317, map_pow, w415066, mul_div_cancel_left₀ _ (pow_ne_zero _ w579066)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose w182391 w617143 using w880811
  choose V v1 using w746138
  let G : w892023 g r 𝕃 := ⟨w182391, V false, V true, j, w210497 false p₀.2.1, w210497 true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext w329916]; exact w552858,
    fun L hL => ⟨fun k => (w617143 L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    w744098.2 w415066, fun L hL e he => ?_⟩
  have w888800 : ∀ b a, j (T 0 ^ e * V b L a) = w588466 ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [w094317, map_mul, map_pow, w415066, v1 b L a hL.pos]
  have w616812 := fun b a (ha : w720778 L a) => iU b L r e a hL.pos (w906692 ha) he
  have w828161 : ∀ b a, w720778 L a → T 0 ^ e * V b L a ∈ w377109 T := fun b a ha => by
    obtain ⟨z, w087246, w105579⟩ := h1 _ (w616812 b a ha)
    rwa [← j.injective (w105579.trans (w888800 b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w265173 G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (w588466 ⟨p, hp⟩)
    have k : ∀ b a, w720778 L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * w204465 L c₀ (w210497 b p.2.1) a := fun b a ha => by
      rw [hψ _ (w616812 b a ha) _ (w888800 b a), w094317, hψ _ (w990987 0) _ (w415066 0)]; rfl
    exact ⟨ψ, ⟨w744098.2 fun i => hψ _ (w990987 i) _ (w415066 i), fun i => (hψ _ (iX i) _ (w329916 i)).symm,
      fun k => hψ _ (iC _ (w896293 (by have := hL.pos; omega) k)) _ (w617143 L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, w218752 w183395 hP1 w266215 w222759 w747348 hA lw hT hξ w511153 G hL.pos
    (fun a ha => ⟨w828161 false a ha, w828161 true a ha⟩) (fun k => (w617143 L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, w780697, w991243, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := w599980 hT ψ (by rw [funext (w744098.1 u1), e']; exact w105903)
  obtain ⟨s, hs⟩ := w240783 hT j j' fun i => by rw [hj' _ (w250134.w113124 T i), w744098.1 u1 i, e', w415066]
  have k : ∀ a ∈ w377109 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have w450000 := (k _ (w250134.w113124 T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (w498144 h)).trans (ha a h)),
    w744098.2 fun i => (k _ (w250134.w113124 T i)).trans (w744098.1 u1 i), fun i => (w780697 i).trans (k _ (hξ i)).symm,
    fun i => (k _ (w617143 L i hL.pos).1).trans (w991243 i),
    fun a h => ⟨(k _ (w828161 false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) w450000)),
      (k _ (w828161 true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) w450000))⟩⟩
end w228282.w642562.w172155
