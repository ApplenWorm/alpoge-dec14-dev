module

public import P.M93973

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w733382 w656511)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (v084743)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w106827)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w551233
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem w528022 (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : w131897 → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem w269787 (hE : w369767 E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : w131897 → Λ} (h : Indep Z E) : w369767 (ψ ∘ E) ∧ Indep (ψ ∘ E) (v908891 Z (φ ∘ E)) := by
  have u : w369767 (v908891 (ψ ∘ E) (φ ∘ E)) := w063112.w523873 hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := w250976.1 u
  exact ⟨u, (Indep.v084743 (h.mono (w063112.w656511 Z)
    (w063112.w733382 E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
theorem w650586 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (w069986 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : w369767 (v908891 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : v050344 (χ ∘ E') y) : w831599 E (c • w851296 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      w831599 (φ ∘ E) (c • w851296 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open w063112 in
  classical
  obtain ⟨w087680, w143549, w680519⟩ := w250976.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, w279863⟩ := w528022 φ hφ
  obtain ⟨s, ψ', hs, -, w449357⟩ := w528022 χ hχ
  obtain ⟨w198964, iK⟩ := w269787 w143549 w449357 w680519
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have w995172 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := w069986 k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have w982777 : Indep (ψ ∘ Z) (v908891 E (χ ∘ E')) := by
    convert (Indep.w381272 (w198964.comp (w904530 μ' w995172)) (iK.mono (w733382 _ μ') (w656511 _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have w647694 : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have w009000 : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      w704569 (φ ∘ Z) (v908891 (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, w647694 _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), v050344 (f ∘ Z) (c • w851296 W (f ∘ Z)) :=
    fun f => (w140289 _).1.smul c _ (w866599 (loc.comp f))
  have n := (w386961 (W := W) (loc.comp ψ)).smul c
  have f₀ := w009000 id fun _ _ => congrArg φ
  have w298886 := (fix φ).mono f₀
  have hT := hy.mono (w240671 E (χ ∘ E'))
  rw [((w715882 (w733382 Z fun x => (ψ x, φ x)) fun _ _ e => w279863.1 e).symm.trans
    (w878789 (w982777.mono (w656511 _) f₀)).1), w658576, ← (w408906 w982777 n (fix ψ) w298886 hT).2,
    w106827 w982777 (w918754 _ _) n (fix ψ)
      ((w140289 _).1.box _ w298886 _ hT)]
  have key := w680648 (w269787 w087680 w279863 (w680519.symm.mono (w733382 _ χ) (w656511 E))).2
    (w240671 _ _) (fun q _ => (w468558 q).le)
    (w140289 _).1.zero (((w140289 _).1.box _ ((fix φ).mono (w009000 φ fun _ _ => id))
      _ (hy.mono (w240671 _ _))).mono (w733382 _ Prod.swap))
  rw [w305512, w305512] at key
  rw [← w542026 (w733382 E fun x => (ψ x, φ x)) fun _ _ e => w279863.1 e]
  exact key
theorem w950940 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (w131897 → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : w369767 E) : v551651 W c (fun E => y (φ ∘ E)) E = v551651 W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := w264918 Γ hE.1
  have b := w904530 φ hφ
  have u := w250976.2 ⟨hE, u', i.symm⟩
  have key := w650586 hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.v062926 (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [w295944 (hy.comp b) c u, w295944 hy c (w250976.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (w063112.w733382 _ _)
      (w063112.w733382 _ _)⟩), w661912 _ (c • _), w661912 _ (c • _)]
  exact key
end w357961.w534253.w357961.w080701.w551233
