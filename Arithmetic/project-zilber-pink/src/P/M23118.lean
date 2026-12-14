import P.M41494
set_option autoImplicit false
noncomputable section
namespace w581521.H.w204819
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798 w581521.v783488 w581521.L NormedSpace
def w721953 : Prop := w911354 fun D M _ _ θ => ∀ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W →
  ∃ (B : Set (w295602 D.n ℝ)) (h : w295602 D.n ℝ → ℂ) (U : w508236 D.n), B ⊆ W ∧ h ∈ w810138.F.w357546 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ w059429 (D.w499190 M) B) ∧ D.w346320 B ∧
    (∀ y ∈ B, D.v970510 U y ∧ B ⊆ D.v460018 U y ∧ ∀ f, D.w750543 f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.w499190 M, ∃ 𝓡 : Subalgebra ℂ (w295602 D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, v089970 γ y ∈ B) ∧ N.w019269.w863079 𝓡 v337716 ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (v089970 γ x) = 0) → ∀ y ∈ B, ∀ z ∈ w398963 U, ∀ γ ∈ Γ,
        F (v089970 γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem w717195 (u1 : w383021) (w780697 : w851666) (key : w369628) (w088828 : w424230) (w589918 : w832119) (w457948 : v824674) (w182488 : w640159) (w519286 : v783488.w980996) (w278846 : v783488.w279442)
    (w555182 : v783488.w827647) (mon : v783488.w776300) (ub : w803620) : w721953 := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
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
  obtain ⟨R, r1, r2⟩ := w088828 D c M a ρ w418446 w193074 h₁ h₂ w583643
  obtain ⟨Φ, hΦ, w120671⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at w120671
  have w739831 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have w464246 := fun f hf p hp => ((w499379 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have w080042 : ∀ γ x, w283547 (R.ρ γ) *ᵥ x = v089970 γ.1 x := fun γ x => congrArg (w283547 · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.w983705 y hy).1, (hV.w983705 y hy).2, fun f hf z => ?_⟩, Γ.map (D.w499190 M).subtype,
    Subgroup.map_subtype_le _, v784864 R, ?_, v929462 u1 w780697 D.mem (fun γ => r1 γ ▸ w787498 (w851393.w206181 γ.2))
      fun w => ⟨_, (r2 w).trans (w758509 _ _).symm⟩, fun F hF x z => ?_⟩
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
      ⟨w464246 f hf p hp, w464246 f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, w575353, 𝓑, -, w747348, w583709⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := w583709 p hp (mem_ball_self w575353)
    have m := (w747348 σ hσ).2 _ (mem_ball_self w575353)
    have t := ((w747348 σ hσ).1 _ (mem_ball_self w575353)).continuousAt
    have t1 := (((w345179 _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 w575353) fun w hw => hcov.w050415 γ hγ _ ((w747348 σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (w468274 γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.w464246.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (w519286 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (w464246 f hf p hp).restrictScalars) ⟨p.1, fun w => w468274 γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.w050415 δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (w080042 δ _)).symm.trans (w084346 key hcov hconn hF (fun γ m => w080042 γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (w922871 (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (w447472 D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (w430843 (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => w304938 D.mem (by
    rw [w343292, h2, sum_mulVec, w963047]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, w758509, sub_mulVec, one_mulVec, w550753, show w430843 (γ j) = w656176 ℚ (γ j) from rfl,
        w490301 (w851393.w206181 (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [w605519, w691207, e, show w343542 (∑ j, t j • (w430843 (γ j) - 1)) = ∑ j, (t j : ℝ) • (w656176 ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [w343542, w430843, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.w050415 β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem w703815 (ch : N.w722121) (w497427 : F.w973823) (al : w655437) (w331580 : F.w410663) (w548667 : w721953) : w750996 := fun D M κ _ θ 𝒯 M0 w654583 hB => by
  have a1 : ∀ x : w295602 D.n ℝ, v089970 1 x = x := fun x => (congrArg (· *ᵥ x) w533388).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.w496948 ⊤ D.y₀ := ⟨w851393.w347119, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
    have hW := (al D M _ θ 𝒯 M0 w654583 hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, w165243, k⟩ := w548667 D M _ θ 𝒯 M0 w654583 hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 w654583 hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, w911673⟩ := (w331580 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.v460018 U y := by
      have := Set.image_mono (f := v089970 γ⁻¹) (show D.X ⊆ _ from fun x m => w911673 ⟨m, w889875⟩)
      rwa [(w851393.w206181 (inv_mem hγ)).2, ← w963817, inv_mul_cancel, v834731] at this
    obtain ⟨F, hF, e⟩ := v952775 ch w165243 P
    obtain ⟨z₁, w674330, e1⟩ := w233520 w497427 t.1 (h7 hx)
    obtain ⟨z₂, w399631, e2⟩ := w233520 w497427 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (w851393.w893910 (w851393.w206181 (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem w674330))
      y hy _ w399631 1 (one_mem _)
    rw [a1, e1, mulVec_neg, w846479, mulVec_mulVec y, mul_eq_one_comm.1 (w426225 _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, w747348, w583709, w462446, w810668, w623347, w355749, Γ, -, 𝓡, st, w165243, k⟩ := w548667 D M _ θ 𝒯 M0 w654583 hB _ hW
  refine ⟨B, h, U, w747348, w583709, w462446, w810668, w623347, fun y hy => ⟨(w355749 y hy).1, (w355749 y hy).2.1, (w355749 y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := v952775 ch w165243 P
  obtain ⟨w, i, e1⟩ := w233520 w497427 (w355749 y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((w355749 y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end w581521.H.w204819
