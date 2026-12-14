import P.M67198

open w357961
open scoped ENNReal

namespace w439130.w906888

private theorem w805897 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    w499643 n (w996693 ℤ f) = w996693 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [w499643, w996693, Prod.ext_iff, hj, hi, eq_comm]

private theorem w972888 {M : v747052 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.v663963 (w499643 n (w996693 ℤ Sum.inl)) ⊓ Y.v663963 (w499643 n (w996693 ℤ Sum.inr)) =
      (X.w530411 Y).map (w996693 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [w805897, w805897]
  ext y
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w336600, v747052.Sub.w708436, v747052.Sub.w509559]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : v556251} {n : Type} [Fintype n] [DecidableEq n] (h : w073616 T T' n) (a : T.w696799 (w354531 v642603))

private def w985674 (g : w354531 v642603) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem w579094 (g : w354531 v642603) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (w985674 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem w207173 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.w530411 B) = ((h.e ι S).w530411 (h.e κ B)).map (w996693 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [v747052.Sub.w747032, OrderIso.map_inf, h.comap, h.comap, w972888]

end Power

theorem w436314 : w078573 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := w985674 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, w088030 := ?_,
    w530411 := ?_, w857491 := ?_ }, fun g ι _ S => w579094 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [w579094]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [w579094, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [w579094]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (w985674 h a g S) (w985674 h a g S')
    rw [w579094, w579094, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [w579094, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [w579094, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [w579094, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [w579094, OrderIso.map_inf, h.comap]
    exact a.w088030 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [w579094, w207173]
    rw [a.map g _ _ (T.w576429 _ (hC hS) _ (hC hB)), a.w530411 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [w579094, h.w857491]
    exact a.w857491 g t _ (hC hS)

end w439130.w906888
