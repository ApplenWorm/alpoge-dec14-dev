import P.M57200
import P.M95539
import P.M92900
import P.M82588
import P.M00724
import P.M28067
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798
open w228282.w468798.P

theorem w441242 : w144929 := by
  intro w519286 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := w519286 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

theorem v485831 : w028416 := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.w050328
  have g1 : w265480 fun u => ‖(β u).1‖ := w337563 fun u hu => (hC u hu).1
  have g2 : w265480 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := w337563 fun u hu => (hC u hu).2
  have w731638 : ∀ j, w265480 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((w856671 (Finset.range (Q.P j).natDegree) _ fun i => w639741 g1 ((Q.P j).coeff i)).mul
      ((w639741 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (w125927 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := w318352 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.w464246 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := w856671 Finset.univ _ fun j : m => w731638 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := w731638 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem w914194 : w170018 := by
  intro c1 w712515 w393428 w892391 w747348 w583709 w615340 w744023 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, w557112, w313712, w289976, w363338⟩ := w892391 g m d1 d2 U v1 C α ρ a X
  have w911673 := w393428 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨w780697, hu2, hsum, w148330, hmem⟩ := w747348 (d1 ⊕ d2) (w768082 g) X.c a X.Δ X.D X.w754461 han w557112 w313712 w289976
  have hw0 : a w780697 ∈ X.D := X.w754461.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a w780697), w ∈ X.D := X.w754461.w575932.mem_nhds hw0
  have w757326 := w583709 (d1 ⊕ d2) (w768082 g) X.c X.D _ X.w754461.w575932 X.w754461.conv han w557112 hmem ⟨a w780697, hw0, w313712 w780697 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → v996760 g (w768082 g × w768082 g) := fun w => (X.s w, fun e => X.w656176 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.w548328 w hw).prod (analyticAt_pi_iff.2 fun e => X.w779332 e.1 e.2 w hw)
  have w050337 : ∀ w ∈ X.D, w897359 U X.Q w (σ w) := fun w hw =>
    ⟨(X.w228561 w hw).1, C.sub (X.w086263 w hw).1, fun j => by
      have := (X.w228561 w hw).2 j
      rw [← (w911673 w hw).1] at this
      exact this⟩
  have w800729 : ∀ w ∈ X.D, (w, σ w) ∈ w364208 U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.w754461.w575932.mem_nhds hw) w050337⟩
  obtain ⟨Γ, hΓ, hcov⟩ := w712515 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a w780697, σ (a w780697)) (w800729 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (w364208 U X.Q) (a w780697, σ (a w780697)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.w754461.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a w780697, σ (a w780697))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact w800729 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have w976298 : ∀ p ∈ connectedComponentIn (w364208 U X.Q) (a w780697, σ (a w780697)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (w800729 _ hw0)
  have hg0 : w906474 ℂ X.w656176 {a w780697} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.w779332 i j _ hw0
  have w573381 : ∀ i : d2, ev (α w780697) (v407895 X.c (.inr i) (a w780697)) = 0 := fun i => by
    have hz := (w911673 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [w363338 _ hw0 _ hz.2, ← (X.val w780697 hu2).1]
    exact w615340 g _ X.w656176 X.σ _ _ hg0 (X.w484214 _ hw0) (hD.mono fun w hw => (w911673 w hw).2.1) (X.w086263 _ hw0).2.1 hz.1
  obtain ⟨E, hE, w000881⟩ := w744023 g d1 d2 (α w780697) (fun i => v407895 X.c i (a w780697))
    (fun i => deriv (fun t => a t i) w780697) w573381 hsum (X.w754151 w780697 hu2)
  refine ⟨w780697, hu2, _, Γ, _, E, hΓ, hcov, hconn, w976298, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, w148330, ?_, hE, w000881⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.w656176 (a w780697) hcov hconn.isPreconnected hΓ w976298 (X.w548328 _ hw0).continuousAt hg0
    (by rw [X.w479701 w780697 hu2]; exact (X.val w780697 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.w086263 w hw).1, w757326 w hw⟩)

theorem w927308 : w502435 := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, w578199⟩ := f2 m n P i hP hind halg
  have hloc : ∀ w579066, MvPolynomial.eval w579066 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball w579066 r) ∧
        ∀ w ∈ ball w579066 r, φ w ∈ (fun p : w052118 g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : w052118 g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball w579066 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro w579066 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc w579066 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.w464246 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.w050415 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : w052118 g (Fin n) Empty => U.x p.2.1) '' S with hA
  have w142865 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => w142865 y hy f hf)
    w578199 (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, w221876⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := w221876 _ (w142865 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' w824370
    funext k
    rw [← h2 a k, w824370, h2]

theorem w566689 : w681391 := by
  intro w711191 w958031 c1 w712515 w519286 f1 w207706 w816711 g m _ U P hP w512847
  set Z := MvPolynomial.zeroLocus ℂ P with w508491
  have w307406 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have w713276 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at w307406
    exact hP.ne_top w307406.symm
  obtain ⟨s, hind, halg⟩ := (w711191 _ m Z id).1 w713276
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have w105903 : w804539 Z fun z => z ∘ i := hind.v063066 e.injective
  have w067769 : ∀ j, w073487 Z (fun z => z ∘ i) fun z => z j := fun j =>
    w073487.w112018 e.symm.injective (by simpa [i] using halg j)
  choose R hR w221876 using w067769
  obtain ⟨Q, hQ⟩ := w958031 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => w634623 A (z ∘ i) (z j)) hc
    have h2 := w221876 j z hz
    simp only [w634623, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ w105903 heq
  rw [w307406] at hdom
  have w005232 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [w508491, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w579066, σ, hσ, w000881⟩ := w207706 g m _ U Q Z i w005232 w512847 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and w000881.eventually_nhds)
  have w800729 : ∀ w ∈ ball w579066 r, (w, σ w) ∈ w364208 U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w579066) hr
  obtain ⟨Γ, hΓ, hcov⟩ := w712515 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w579066, σ w579066) (w800729 _ h0)
  have hgr : ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w579066 r) := (convex_ball w579066 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w579066, σ w579066)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact w800729 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have w976298 : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (w800729 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066), ∀ j,
      AnalyticAt ℂ (fun q : w052118 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : w052118 g (Fin s.card) Empty => q.2.1) (U.w464246 _ (w976298 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨w976298 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact w519286 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w579066, σ, hσ.continuousAt, (hgr.and w000881).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact w519286 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w579066, σ, hσ.continuousAt, (hgr.and w000881).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    w816711 g m U _ P i Q.h _ Γ hP w105903 (fun j => ⟨R j, hR j, w221876 j⟩) hΓ hcov hconn.nonempty hS⟩


theorem w752563 : w759328 := by
  intro _ g d _ w656176 σ w z hg hσ hf hd h0
  have hT : ∀ i j, AnalyticAt ℂ (fun v : w541248 g => g.w193074.map (MvPolynomial.eval v) i j) (σ w) := fun i j =>
    AnalyticAt.aeval_mvPolynomial (fun q => analyticAt_pi_iff.1 analyticAt_id q) _
  have hT' : ∀ i j, AnalyticAt ℂ (fun y => g.w193074.map (MvPolynomial.eval (σ y)) i j) w := fun i j =>
    AnalyticAt.comp (f := σ) (hT i j) hσ
  have hc : ∀ (A : v460876 g ℂ) i j, AnalyticAt ℂ (fun _ : d → ℂ => A i j) w := fun _ _ _ => analyticAt_const
  have c0 : ∀ A : v460876 g ℂ, w069117 ℂ (fun _ : d → ℂ => A) w z = 0 := fun A => by ext i j; simp [w069117]
  have h1 := (w741565 (𝕜 := ℂ) hf z).trans (c0 0)
  have h2 : w069117 ℂ (fun y => g.w193074.map (MvPolynomial.eval (σ y))) w z = 0 := by
    rw [w716633 (f := fun v : w541248 g => g.w193074.map (MvPolynomial.eval v)) (fun i j => (hT i j).differentiableAt)
      hσ.differentiableAt, h0]
    ext i j
    simp [w069117]
  rw [w917986 (w132309 (w132309 (hc _) hT') fun i j => hg i j w rfl) (hc _), w917986 (w132309 (hc _) hT')
    fun i j => hg i j w rfl, w917986 (hc _) hT', c0, c0, h2] at h1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  set a := g.w193074.map (MvPolynomial.eval (σ w))
  set b := g.w418446.map (MvPolynomial.eval (σ w))
  have hab : a * b = 1 := by rw [← Matrix.map_mul, g.inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : (1 - g.E) * (a * w656176 w) * g.E = 0 := by rw [← Matrix.mul_assoc]; exact hf.self_of_nhds
  have h4 : a * w656176 w * ((w656176 w)⁻¹ * b) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd.isUnit, hab]
  have hE := g.inv.2
  generalize a * w656176 w = m at h3 h4
  generalize hm' : (w656176 w)⁻¹ * b = m' at h4
  have h5 : m * g.E = g.E * m * g.E := by rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h3
  have w911673 : (g.E * m' * g.E + (1 - g.E)) * (g.E * m * g.E + (1 - g.E)) = 1 := by
    have e1 : g.E * m' * g.E * (g.E * m * g.E) = g.E := by
      rw [Matrix.mul_assoc (g.E * m'), ← Matrix.mul_assoc g.E, ← Matrix.mul_assoc g.E, hE, ← h5, Matrix.mul_assoc,
        ← Matrix.mul_assoc m', mul_eq_one_comm.1 h4, Matrix.one_mul, hE]
    rw [add_mul, mul_add, e1]
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E]
    abel
  have h7 : m * (g.E * m' * g.E) = g.E := by
    have := congrArg (· * g.E) (mul_eq_one_comm.1 w911673)
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E,
      sub_self, add_zero] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5]
    simpa only [Matrix.mul_assoc] using this
  have w376869 : m' * g.E = g.E * (m' * g.E) := by
    conv_lhs => rw [← h7, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul, Matrix.mul_assoc]
  show (1 - g.E) * a * (w069117 ℂ w656176 w z * (w656176 w)⁻¹) * b * g.E = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ b, hm', Matrix.mul_assoc, w376869, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

end w581521.v783488
