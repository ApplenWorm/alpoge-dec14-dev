import P.M88631

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}
  {S : Set (C × C')}

private theorem w248564 {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.w817967 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.w817967 a) Q ≠ 0 := by
  have c : Continuous Y.w817967 := continuous_pi fun i =>
    (w750543.v887515 (Y.w175774.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem w340695 {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i, x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem w377064 {σ : Γ} {a b : V (Fin g)} (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.w817967 a) Q) = c * eval (Y.w817967 b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := w051455.w107686.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (w051455.w882237 (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (w340695 hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ => ?_⟩
  rw [← w119904 (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.w817967 a) Q

private theorem w913894 (h : Y.w127666 Y' d S) {G} (hG : Y.w581457 Y' d S G) (σ : Γ) :
    Y.w581457 Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := w377064 (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.w050415 σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := w377064 (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (w051455.w107686 (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem w414413 (h : Y.w127666 Y' d S) {G H} (hG : Y.w581457 Y' d S G) (hH : Y.w581457 Y' d S H) (a i j) :
    eval (Y.w817967 a) (G i) * eval (Y.w817967 a) (H j) =
      eval (Y.w817967 a) (G j) * eval (Y.w817967 a) (H i) := by
  have := h.dense (d + d) (by unfold w289046; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem w479864 (h : Y.w127666 Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.w581457 Y' d S G) (hH : Y.w581457 Y' d S H) (w130028 : Y.w581457 Y' d (Y.v076777 Y' U) G)
    (w093005 : Y.w581457 Y' d (Y.v076777 Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (w924299 (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [w248564 hi, w248564 hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := w130028.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := w093005.2.2 b (W b) ⟨b, rfl⟩
  refine w051455.w075864.2 ((w737193 (w051455.w882237 _)).2 fun r s => ?_)
  have := w414413 h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (w340695 hc hb) (w340695 hc' hb'))
  linear_combination this

theorem w051455.w127666.w243982 (h : Y.w127666 Y' d S) :
    ∃ U G, Y.w920197 Y' U ∧ Y.w581457 Y' d S G ∧ Y.w581457 Y' d (Y.v076777 Y' U) G := by
  obtain ⟨G, hG⟩ := h.w898501
  obtain ⟨U, lin, ker, hU⟩ := h.w226178 hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.w226178 (w913894 h hG σ)
  have e := w479864 h hG (w913894 h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (w924299
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [w248564 hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := w377064 (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (w340695 hc hb)
  refine w051455.w107686.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem w807827 {W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ a, Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i => key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [w502884] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [w502884] using congrArg (fun v => v.2 i) hl⟩

private theorem v576370 (h : Y.w127666 Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.w581457 Y' d S G) (hH : Y'.w581457 Y d (Prod.swap ⁻¹' S) H) (w130028 : Y.w581457 Y' d (Y.v076777 Y' U) G)
    (w093005 : Y'.w581457 Y d (Y'.v076777 Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) := fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.w817967 a) (aeval G (H i)) * Y.w817967 a j =
      eval (Y.w817967 a) (aeval G (H j)) * Y.w817967 a i := fun a i j => by
    have := h.dense (d * d + 1) (by unfold w289046; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, w119904 (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.w817967 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := w130028.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, w119904 (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (w340695 hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine w924299 ?_
    filter_upwards [w248564 h₀] with b hb
    obtain ⟨c, hc⟩ := w130028.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := w093005.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have w573381 : ∀ r, eval (Y.w817967 b) (aeval G (H r)) = c ^ d * c' * Y.w817967 (W (U b)) r := fun r => by
      simp only [ev, hc, w119904 (hH.1 _), hc', mul_assoc]
    refine w051455.w075864.2 ((w737193 (w051455.w882237 _)).2 fun r s => ?_)
    have := minor b r s
    rw [w573381, w573381, mul_assoc, mul_assoc _ _ (Y.w817967 b r)] at this
    exact mul_left_cancel₀ (w340695 w573381 hb) this
  rw [← sub_eq_zero]
  refine w807827 (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem w051455.w127666.w867373 (h : Y.w127666 Y' d S) (h' : Y'.w127666 Y d (Prod.swap ⁻¹' S)) :
    ∃ U : V (Fin g) ≃ₗ[ℝ] V (Fin g), Y.w920197 Y' U ∧ Y'.w920197 Y U.symm := by
  obtain ⟨U, G, hU, hG, w130028⟩ := h.w243982
  obtain ⟨W, H, hW, hH, w093005⟩ := h'.w243982
  exact ⟨LinearEquiv.ofLinearMap U W (v576370 h' hH hG w093005 w130028) (v576370 h hG hH w130028 w093005), hU, hW⟩

end w595962
