import P.M87065
import P.M93021

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}
  {S : Set (C × C')} {G : Fin m' → MvPolynomial (Fin m) ℂ}

private theorem w363425 {ι κ : Type} (x : κ → ℂ) (H : ι → MvPolynomial κ ℂ) (Q : MvPolynomial ι ℂ) :
    eval x (aeval H Q) = eval (fun i => eval x (H i)) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all

private theorem w247572 {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f)
    (Q : MvPolynomial ι ℂ) : Differentiable ℂ fun z => eval (f z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' a b => simpa only [map_add] using a.fun_add b
  | mul_X p i a => simpa only [map_mul, eval_X] using a.fun_mul (differentiable_pi.1 h i)

private theorem w051455.w127666.w712243 (h : Y.w127666 Y' d S) {r : ℕ} (hr : r ≤ w289046 g q d)
    {Q : MvPolynomial (Fin m) ℂ} (hQ : Q.IsHomogeneous r)
    (z : ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → eval (Y.w817967 a) Q = 0) (a : V (Fin g)) :
    eval (Y.w817967 a) Q = 0 := by
  refine h.dense r hr Q hQ (fun a ⟨p, hp, e⟩ => ?_) a
  obtain ⟨a', e'⟩ := Y'.cover.surjective p.2
  exact z a a' (by rwa [← e, e'])

private theorem w051455.w127666.v527359 (h : Y.w127666 Y' d S) (hG : Y.w581457 Y' d S G) (a : V (Fin g)) :
    ∃ a', ∃ c : ℂ, (fun i => eval (Y.w817967 a) (G i)) = c • Y'.w817967 a' := by
  by_contra! k
  obtain ⟨f, Λ, M⟩ := Y'.w175774.w039242
  obtain ⟨P, hP⟩ := Y'.cover.w499241.w867373
  obtain ⟨Q, Q₁, Q₂, Q₃⟩ := M.w261796 Y'.w175774 (y := fun i => eval (Y.w817967 a) (G i))
    (fun e => k 0 0 (e.trans (zero_smul _ _).symm)) fun z c e => by
      obtain ⟨a', rfl⟩ := P.surjective z
      obtain ⟨u, -, hu⟩ := M.value a'
      rw [hP, hu, smul_smul] at e
      exact k a' _ e
  refine Q₃ ((w363425 _ G Q).symm.trans (h.w712243 ?_ (Q₁.aeval G hG.1) (fun b b' hb => ?_) a))
  · rw [w289046, mul_comm d]
    omega
  · obtain ⟨c, hc⟩ := hG.2.2 b b' hb
    rw [w363425, funext hc, w119904 Q₁]
    exact mul_eq_zero_of_right _ (Q₂ _)

private theorem w051455.w465916 (Y : w051455 g q m C Γ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    (∀ i, (D i).IsHomogeneous 4) ∧ ∀ a i, eval (Y.w817967 a) (D i) = Y.w817967 (2 • a) i := by
  obtain ⟨D, hD⟩ := Y.w175774.w465916
  exact ⟨D, fun i => (hD i).1, fun a i => ((hD i).2 _).symm.trans (congrArg _ (smul_comm _ _ _))⟩

private theorem w051455.w127666.w465916 (h : Y.w127666 Y' d S) (hG : Y.w581457 Y' d S G) {a a' : V (Fin g)}
    {c : ℂ} (c₀ : c ≠ 0) (e : ∀ i, eval (Y.w817967 a) (G i) = c * Y'.w817967 a' i) :
    ∃ c' : ℂ, ∀ i, eval (Y.w817967 (2 • a)) (G i) = c' * Y'.w817967 (2 • a') i := by
  obtain ⟨D, D₁, D₂⟩ := Y.w465916
  obtain ⟨D', D₃, D₄⟩ := Y'.w465916
  have v : ∀ {b b'} {u : ℂ}, (∀ i, eval (Y.w817967 b) (G i) = u * Y'.w817967 b' i) → ∀ i j,
      eval (Y.w817967 b) (aeval D (G i) * aeval G (D' j)) =
        eval (Y.w817967 (2 • b)) (G i) * (u ^ 4 * Y'.w817967 (2 • b') j) := fun hb i j => by
    rw [map_mul, w363425, w363425, funext (D₂ _), funext hb, w119904 (D₃ j), D₄]
  have w : ∀ i j, (aeval D (G i) * aeval G (D' j)).IsHomogeneous (4 * d + d * 4) := fun i j =>
    ((hG.1 i).aeval D D₁).mul ((D₃ j).aeval G hG.1)
  refine (w737193 (w051455.w882237 _)).2 fun i j => ?_
  have := h.w712243 (by rw [w289046]; omega) ((w i j).sub (w j i)) (fun b b' hb => by
    obtain ⟨u, hu⟩ := hG.2.2 b b' hb
    obtain ⟨u', hu'⟩ := hG.2.2 (2 • b) (2 • b') (by simpa only [map_nsmul, Prod.smul_mk] using h.double _ hb)
    rw [map_sub, v hu, v hu, hu', hu']
    ring) a
  rw [map_sub, v e, v e] at this
  exact mul_left_cancel₀ (pow_ne_zero 4 c₀) (by linear_combination this)

private theorem w051455.w127666.v768555 (h : Y.w127666 Y' d S) (hG : Y.w581457 Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, w443008 Y'.cover.Ω (U a) = T *ᵥ w443008 Y.cover.Ω a) ∧
      ∀ a, ∃ c : ℂ, ∀ i, eval (Y.w817967 a) (G i) = c * Y'.w817967 (U a) i := by
  obtain ⟨f, Λ, M⟩ := Y.w175774.w039242
  obtain ⟨f', Λ', M'⟩ := Y'.w175774.w039242
  obtain ⟨P, hP⟩ := Y.cover.w499241.w867373
  obtain ⟨P', hP'⟩ := Y'.cover.w499241.w867373
  choose u u₀ hu using M.value
  choose u' w074022 hu' using M'.value
  rw [← hP] at hu
  rw [← hP'] at hu'
  have e : ∀ a i, eval (f (P a)) (G i) = u a ^ d * eval (Y.w817967 a) (G i) := fun a i => by
    rw [hu]
    exact w119904 (hG.1 i) _ _
  have up : ∀ {a a'} {c : ℂ}, (∀ i, eval (Y.w817967 a) (G i) = c * Y'.w817967 a' i) →
      (fun i => eval (f (P a)) (G i)) = (u a ^ d * c / u' a') • f' (P' a') := fun {a a' c} k => funext fun i => by
    rw [e, k, hu', smul_smul, div_mul_cancel₀ _ (w074022 a'), ← mul_assoc]
    rfl
  have down : ∀ {a a'} {c : ℂ}, (fun i => eval (f (P a)) (G i)) = c • f' (P' a') →
      ∀ i, eval (Y.w817967 a) (G i) = c * u' a' / u a ^ d * Y'.w817967 a' i := fun {a a' c} k i => by
    have := congrFun k i
    rw [e, hu', smul_smul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (u₀ a)), mul_comm]
    exact this
  obtain ⟨T, hT⟩ := M'.embeds.w340748 (Φ := fun z i => eval (f z) (G i))
    (differentiable_pi.2 fun i => w247572 M.embeds.differentiable _)
    (fun z => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', c, k⟩ := h.v527359 hG a
      exact ⟨_, _, up (congrFun k)⟩)
    (fun z => by
      obtain ⟨i, hi⟩ := hG.2.1
      have := e 0 i
      rw [map_zero P] at this
      exact mul_ne_zero (pow_ne_zero _ (u₀ 0)) hi (this.symm.trans (congrFun z i)))
    (by
      obtain ⟨c, k⟩ := hG.2.2 0 0 (by rw [map_zero, map_zero]; exact h.zero)
      exact ⟨_, by simpa only [map_zero] using up k⟩)
    fun z w c c₀ k => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', rfl⟩ := P'.surjective w
      obtain ⟨c', k'⟩ := h.w465916 hG (div_ne_zero (mul_ne_zero c₀ (w074022 a')) (pow_ne_zero _ (u₀ a))) (down k)
      exact ⟨_, by simpa only [map_nsmul] using up k'⟩
  refine ⟨P'.symm.toLinearMap ∘ₗ T.restrictScalars ℝ ∘ₗ P.toLinearMap, ⟨LinearMap.toMatrix' T, fun a => ?_⟩, fun a => ?_⟩
  · rw [← hP, ← hP', LinearMap.toMatrix'_mulVec]
    exact P'.apply_symm_apply _
  · obtain ⟨c, k⟩ := hT (P a)
    exact ⟨_, down (k.trans (congrArg (fun w => c • f' w) (P'.apply_symm_apply _).symm))⟩

theorem w051455.w127666.w226178 (h : Y.w127666 Y' d S) (hG : Y.w581457 Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, w443008 Y'.cover.Ω (U a) = T *ᵥ w443008 Y.cover.Ω a) ∧
      (∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0) ∧ Y.w581457 Y' d (Y.v076777 Y' U) G := by
  obtain ⟨U, hU, k⟩ := h.v768555 hG
  have ker : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0 := fun a ha => by
    obtain ⟨c, hc⟩ := w051455.w075864.1 (ha.trans (map_zero _).symm)
    have c₀ : c ≠ 0 := fun z => Y.w882237 a (funext fun i => by simp [hc, z])
    have e : ∀ i, eval (Y.w817967 a) (G i) = c ^ d * eval (Y.w817967 0) (G i) := fun i => by
      rw [funext hc, w119904 (hG.1 i)]
    obtain ⟨u, hu⟩ := k a
    obtain ⟨w, hw⟩ := k 0
    obtain ⟨j, hj⟩ := hG.2.1
    have u₀ : u ≠ 0 := fun z => mul_ne_zero (pow_ne_zero d c₀) hj (by rw [← e, hu, z, zero_mul])
    refine (w051455.w075864.2 ⟨c ^ d * w / u, fun i => ?_⟩).trans (map_zero _)
    rw [div_mul_eq_mul_div, eq_div_iff u₀, mul_comm, ← hu, e, hw, map_zero U, mul_assoc]
  refine ⟨U, hU, ker, hG.1, hG.2.1, fun a a' ⟨b, hb⟩ => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj hb
  have := ker (a - b) (by rw [map_sub, e, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, e'] at this
  obtain ⟨c, hc⟩ := w051455.w075864.1 this
  obtain ⟨u, hu⟩ := k a
  exact ⟨u * c, fun i => by rw [hu, hc, mul_assoc]⟩

end w595962
