import P.M83250
import P.M47427
import P.M42555
import P.M50732
import P.M68165
import P.M73764
import P.M83603
set_option autoImplicit false

open MvPolynomial w242173.K w595962 w595962.v834990 w249175.P.w160693 in
theorem w249175.P.w589535 : w249175.w390492 := by
  intro g e W c ε θ w457948 T _ x τ ρ P y w253539 H
  have sg := w457948.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, w420966⟩ := w239205.T.w532184 sg
  obtain ⟨π, hπ⟩ := sg.w867373
  have w165243 : ∀ v, v779970 4 W (((4 : ℕ) : ℝ) • v) = v821038 4 W v := fun v => _root_.funext (w791820 sg _)
  have w687516 : ∀ v, v821038 4 W v ≠ 0 := fun v => w165243 v ▸ w971493 sg ev four_ne_zero _
  have w575353 : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ v821038 4 W v = s • w619250 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.w176660 4 v).symm.trans_ne (w687516 v)), (sg.w176660 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ v779970 4 W a = s • w619250 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := w575353 v
    exact ⟨_, s, a, (w165243 v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ v779970 4 W a = s • w619250 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := w575353 (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← w165243, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : w400591 (v779970 4 W) := w031822 sg ev id
  obtain ⟨F, w456038, w475049⟩ := w676138 w420966.diff w420966.ne w420966.w729444 r1 r2
  obtain ⟨f, free⟩ := w445927 F cp w456038 fun a => w101943 (w475049 a)
  have dep : ∀ L : (w529675 (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (w100696 g 4) ∧ ∀ a, eval (L (v779970 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := w909738 (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, w884518 4 W 1 fun a => L (v779970 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := v957874 L k
      simp only [b]
      exact w884518.eval (w := 1) (w727009 sg ev) a
    exact w301379 (fun a => L (v779970 4 W a)) h1 h2 fun i =>
      w361913 g (w884518.v728609 sg ev four_ne_zero (by positivity) (fun u => w884518.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => w253539 (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := w420966.v417229 n0 fun R d hR w684590 => by_contra fun n => by
    obtain ⟨Q, w087246, w105579, w358612⟩ := w810094 (p := v779970 4 W) 0 (v113605 fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (w619250 4 W z) R = 0 := w684590 z
      rw [q, w481299 hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := w354140 _ Q w087246
    refine w358612 ?_
    rw [hr, w249175.P.w160693.w401430]
    refine w566004 e r (fun t => w249175.v454453 _ (x t)) (w249175.v454453 _ y) H fun t => ?_
    obtain ⟨v, w573381⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v w573381.symm
    have u := w105579 (((4 : ℕ) : ℝ) • v)
    rw [w165243, hs, w481299 w087246] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (w687516 v))))
    rw [hr, w249175.P.w160693.w401430] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := w575353 v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : v821038 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, w249175.P.w621890.v467982 e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (w687516 v))) (congrFun (q.symm.trans hb))⟩
