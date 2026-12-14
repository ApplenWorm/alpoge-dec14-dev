import P.M63113
import P.M84161
import P.M67268
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace w403962
open w357961 w357961.w075803

def w521353 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → w226370) (z : σ → ℝ)
  (π : ℝ), w265253 Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  w225284 Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def w436097 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (π : ℝ), (∀ α, Loc (Z α)) → w225284 Z (fun _ => q) π →
  ∃ E, w239044 q Z E π

def w047410 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (I K : Finset v642603) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set v642603)) →
  w225284 Z (fun _ => q) π →
  ∃ (E : σ → w131897 → ZMod q) (I' : Finset v642603), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set v642603) ∪ I')) ∧ w239044 q Z E π

def w699936 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → w226370) (E : σ → w131897 → ZMod q) (p π : ℝ), w239044 q Z E p → w587580 Z Z' π →
  w239044 q Z' E (p + π)

def w024346 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p : ℝ), w239044 q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : w354531, w239044 q (w982874 g Z) (fun α => w205776 g (E α)) p

def w237138 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p : ℝ)
  (Y : τ → w226370) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  w239044 q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  w239044 q Y (fun β ω => Φ (fun α => E α ω) β) p

def w862195 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  w239044 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  w239044 q (w626543 Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def w482469 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (E' : σ → w131897 → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → w239044 q (w626543 Z α γ β χ) E' p →
  ∃ E, w239044 q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def w322897 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p : ℝ), w239044 q Z E p →
  ∀ e : τ ↪ σ, w239044 q (Z ∘ e) (E ∘ e) p

def w614033 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (E E' : σ → w131897 → ZMod q) (p p' : ℝ), w239044 q Z E p → w239044 q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  w080701.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem w388159 : w521353 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (w016296.w537913 hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => w631431 (z α))).trans (add_le_add ht ?_)
  refine (w059237 z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, w017908, w883264, le_refl]
  · exact w790946 (z α) (hQ α)

theorem w019814 : w436097 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := w016296.w534442 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem w554613 : w047410 := by
  intro σ _ _ q _ Z I K π w512847 hR
  obtain ⟨E₀, J, hd, w636585, w513829⟩ := w080701.w945056 (σ → ZMod q) (I ∪ K)
  have w089572 : DependsOn E₀ ((I ∪ J : Finset v642603) : Set v642603) :=
    (w080701.w063112.w963161 w513829).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset v642603) : Set v642603) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (w512847 α fun i hi => e i (by simp [hi]))
  have w797567 : Loc fun ω α => Z α ω % (q : ℤ) :=
    (w080701.Loc.v361912 fun α => ⟨I, w512847 α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := w636585.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := w080701.w872715 w089572 hZc
    (ε := w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q)) fun A => by
      rw [← w016296.w609340 w636585, w215416]
      have h := (abs_sub_le_iff.1 (w432948 (w682678.map fun ω α => ((E₀ ω α).val : ℤ))
        (w682678.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (w208564 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (w208564 w797567) MeasurableSet.of_discrete] at h
      simpa [v780494] using h
  have w573381 := w080701.w063112.w482408 hg w089572
  refine ⟨fun α ω => w205776 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (w573381 fun i hi => e i (by simpa using hi)) α,
    w636585.w205776 g, (w016296.w344807 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem w735269 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem w847934 : w699936 := by
  intro σ _ _ q _ Z Z' E p π h w512847
  refine ⟨h.1, (w016296.w344807 fun ω ⟨α, hα⟩ => ?_).trans
    ((w735269 _ _).trans (add_le_add h.2 w512847))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem w806348 : w024346 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.v908891 (w080701.Loc.v361912 hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.w205776 g, (w080701.w428642 g hA).le.trans h.2⟩

theorem w173900 : w237138 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs w512847
  refine ⟨h.1.comp (w080701.w904530 Φ hs),
    (w016296.w344807 fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (w512847 ω)) β)

theorem w638604 : w862195 := by
  intro σ _ _ q _ Z E p α γ β χ h w713276 hu
  have w512847 : ∀ ω, w016296.w474792 α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (w626543 Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [w016296.w474792, w626543]
    · simp [w016296.w474792, w626543, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => w016296.w474792 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [w016296.w474792]
    · simp [w016296.w474792, hδ]
  rw [hE]
  exact w173900 q Z E p _ _ h (w016296.w423247 w713276 hu _) w512847

theorem w943663 : w482469 := by
  intro σ _ _ q _ Z E' p α γ β χ w713276 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have w105913 : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have w512847 : ∀ ω, w016296.w474792 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (w626543 Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [w016296.w474792, w626543, Function.update_apply, w713276.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [w016296.w474792, w626543, hδ]
  refine ⟨fun δ ω => w016296.w474792 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    w173900 q _ E' p Z _ h (w016296.w423247 w713276 w105913 _) w512847, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [w016296.w474792, Function.update_apply, w713276.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [w016296.w474792, hδ]

theorem w378540 : w322897 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact w173900 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem w812150 : w614033 := by
  intro σ _ _ q _ Z E E' p p' hE w745764 hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).v908891 (w745764.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have w176568 := w080701.w304879 hloc 0
  rw [ZMod.card] at w176568
  set r := v780494 fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (w016296.w344807 fun ω hω => ?_).trans
      ((w735269 _ _).trans (add_le_add hE.2 w745764.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have w427748 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have w463900 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr w463900]

end w403962
