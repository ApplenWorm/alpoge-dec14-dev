import Mathlib
import P.M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w271810 : w550060 := by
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
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    w816711 g m U _ P i Q.h _ Γ hP w105903 (fun j => ⟨R j, hR j, w221876 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem w326599 : w553124 := by
  intro w441847 w367541 w345179 w513187 w066881 w337210 w182488 w954059 w278846 mon w983705 g
  obtain ⟨M₀, w646646, w378092⟩ := w441847 g
  refine ⟨M₀, w646646, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := w378092 M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ w499241 g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have w865262 : ∀ τ ∈ W, sym (w074208 τ) = τ ∧ w074208 τ ∈ w624951 g := fun τ h => by
    have := (w367541 g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ w499241 g; rw [this]; exact hWs τ h⟩
  obtain ⟨w565506, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.w344779 w565506 (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, w976298, hx⟩ := w066881 g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, w512847, hiff⟩ := w182488 g M 𝒯 hL c₀ T hT W hW ⟨w074208 w565506, ⟨(w865262 _ hτ1).2, by
    rw [(w865262 _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(w865262 _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, w346592⟩ := w954059 g _ U P hP (by rw [w976298, hx]; exact w512847)
  rw [w976298, hx] at hS
  rw [hx] at w346592
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ w624951 g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (w949109.w279111 S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (w337210 g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have w739831 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact w739831 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, w739831 p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := w865262 τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := w346592 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have w911673 := h3.2.1
    rw [h1] at w911673
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨w814753 M τ c₀ / w814753 M (sym p.2.1) c₀, div_ne_zero w911673 h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [w598970, Option.elim, v455516, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ w911673]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (w529675 g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : w052118 g (Fin n) Empty => MvPolynomial.eval (w814753 M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : w052118 g (Fin n) Empty => q.2.1)
        ((w513187 g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (w278846 g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => w983705 g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [w845290] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.w050415 _ hγ p hp, ((w345179 g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end w810138.w468798
