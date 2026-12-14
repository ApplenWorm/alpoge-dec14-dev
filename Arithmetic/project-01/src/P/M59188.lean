import P.M74913
import P.M99828
import P.M87841

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w357067 w357067.w664428 Matrix Filter Topology w439130.w611278 AlgebraicGeometry

theorem w003471 : w548258 := by
  intro M hM w376869 K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy w560527 c
  obtain ⟨e, he⟩ : ∃ e : w340002 →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L w340002 := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L w340002 := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K w340002) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : w236420 (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : w421579 Ω := s
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin A.dim) →+ w632472 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ w443008 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (w502884 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, w996971 Ω (Sum.elim l.1 l.2)⟩)
  have tr : w062698 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← w996971, ← hP] at q
    exact w118873.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (w118873.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := w971154 s (w450659 hM)
  have diff := w093723 (M := M) s
  obtain ⟨n, a, O, f, w848696, h⟩ := w427670 x i ((diff c).comp T.symm.differentiable)
    ((diff (w450659 hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = w450659 hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((w304546 M Ω · (w450659 hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : w391106 B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := w488465 e hσ
        obtain ⟨Q, rfl⟩ := w996960 (w491231 w123946.v490912) rfl (by positivity) o
        exact ((w409063.w462507 rfl _ _ (w509223 hσ) Q).trans (w409063.w462507 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from w560527 (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (w350878 B e rfl (((w300491.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := w147097 g₀ s hM.ne' (.trans (by decide) w376869) hy
      obtain ⟨phase, k⟩ := w358078 tr principal hM.ne' w376869 (w345432 g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (w376869.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (v790910.w300491.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, w568087, hκ⟩ := w637125 (M := M) s ((M : ℝ) • b)
      have v (c) : w304546 M Ω z c = κ * w855666 c * v821038 M Ω b c := by
        rw [w242173.K.v821038, ← w791820 s, ← hκ, w371225, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (w037338 s (even_iff_two_dvd.2 (.trans (by decide) w376869)) hM.ne').2
        (w443008 Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.w176660, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ w568087, mul_left_comm (w855666 _), mul_div_mul_left _ _ (w561525.w714227 _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (w300491.v207258 (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | w304546 M Ω z (w450659 hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ w300491.v207258 (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, w848696, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.w499379 O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ w304546 M Ω z (w450659 hM) ≠ 0 := by
      by_contra! q
      exact ne ((w188292.w513605 isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((w704945 x (w848696.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (w450659 hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [w518980, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end w595962
