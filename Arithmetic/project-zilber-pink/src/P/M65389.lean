import P.M72342
import P.M82588
import P.M17692
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798
open w810138 (w478944 w890648)
variable {D : w063846} {M : ℕ}

theorem v928440 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : w810138.F.v827334 X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ w370598 X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.w344779 y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem w388983 (n1 : w966260) (t1 : w810138.w240694) : w834761 := by
  intro w589918 w888237 w345313 w953975 core mon top w956829 ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ w754461 h0
  classical
  obtain ⟨c, hc⟩ := w589918 D
  obtain ⟨a₀, ρ₀, w418446, w193074, w583643, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w723868 := fun t ht => c.bij.2 _ (w754461.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (w723868 t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have w499379 : w810138.w750543 fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (w754461.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (w499379 p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, w624511⟩ := v928440 hB.model (w754461.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, w976298, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ w418446 w193074 h₁ h₂ w583643 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := w976298 ▸ ⟨(w723868 0 hz).1, by rwa [Set.mem_preimage, (w723868 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, w164545⟩ := conn D c M a₀ ρ₀ w418446 w193074 h₁ h₂ w583643 κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v w573381 => ⟨Finset.prod_ne_zero_iff.1 (w976298.subset w573381).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := w888237 _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := w754461.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((w723868 t ht).2.1.symm.trans ((congrArg c.pt this).trans (w723868 0 hz).2.1))
  have w582664 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : v930451 C _ (min ρ 1) a := ⟨p0, hP.w408794.mono w582664, hP.mem.mono_left w582664, hP.w513605.mono w582664, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.w513605 hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.w978944 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (w582664 h)⟩,
    fun p => (hP.w846424 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (w582664 h)⟩,
    fun i j => (hP.w944036 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (w582664 h)⟩⟩
  obtain ⟨R⟩ := w345313 _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := w953975 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, w511153, cn, -, sec, -, lie, w754151, hE, w000881⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ w418446 w193074 h₁ h₂ w583643 _ _ _ S Γ w511153 cn
  have w747348 : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.w479701 u h)).trans (w723868 u (w747348 u h)).2.1
  have w457948 := (top D c M a₀ ρ₀ w418446 w193074 h₁ h₂ w583643 _ Γ V 𝔥 E _ (w723868 u (w747348 u hu)).1 · hV lie w754151 w000881 rfl)
  replace w457948 := w457948 ⟨_, (sec _ (X.w754461.maps hu)).1, congrArg c.pt (X.w479701 u hu)⟩
  obtain ⟨w450000, w456038⟩ := hV.w983705 _ ⟨_, (sec _ (X.w754461.maps hu)).1, hS u hu⟩
  obtain ⟨w475049, w303567, w824431⟩ := w956829 D V y u w754461 (w747348 u hu) w450000.1 (mem_of_superset (X.w754461.isOpen.mem_nhds hu)
    fun w hw => w456038 ⟨_, (sec _ (X.w754461.maps hw)).1, hS w hw⟩)
  refine ⟨V, w475049, w824431, fun a' b ha hb => ?_⟩
  have h1 := w686264 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ w754461.1 w499379 ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := w686264 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, w164545, hx]
        exact congrArg (w810138.F.v343061 θ c₀ · (f p)) (w723868 u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(w723868 u (w747348 u hu)).2.1, ← w303567] at w457948
  rw [Fintype.card_coe] at hE
  omega

theorem w227174 : w553124 := by
  intro w589918 w457948 w182488 w278846 w555182 mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := w589918 D
  obtain ⟨a, ρ, w418446, w193074, w583643, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨w223984, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne w223984 (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, w624511⟩ := v928440 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, w976298, hx, sep, -⟩ := ub D c M a ρ w418446 w193074 h₁ h₂ w583643 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := w182488 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, w512847, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨w223984, hy1, w624511⟩
  have hxp : ∀ v, U.x v = w719675 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have w865262 : ∀ y ∈ w370598 D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = w719675 θ c₀ 𝒰 y := fun y h =>
    ⟨w976298 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, w346592⟩ := w555182 _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := w512847 hz
    exact ⟨_, (w865262 y hy).1, (w865262 y hy).2⟩
  have hO := fun p hp => w976298.subset (hS p hp).1.2.1
  have ac := fun (γ : D.w499190 M) p hp => (congrArg c.pt (w300216 γ (hO p hp).1)).trans (w583643.v749107 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ w418446 w193074 h₁ h₂ w583643 _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, w120671⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at w120671
  have w739831 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.w983705,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact w739831 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, w739831 p hp, (w120671 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (w120671 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := w346592 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (w865262 y h3).1 (hpx.trans (w865262 y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact w278846 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((w499379 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((w499379 f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.w499190 M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.w304938 D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.w050415 δ hδ p hp, (ac δ p hp).trans (congrArg (v089970 · _) e)⟩
    · rw [L.w343292, h2, sum_mulVec, L.w963047]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.w758509, sub_mulVec, one_mulVec, L.w550753, L.w490301 (w851393.w206181 (lv j))]
end w581521.v783488
