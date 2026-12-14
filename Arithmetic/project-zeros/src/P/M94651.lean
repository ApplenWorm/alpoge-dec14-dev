module
public import P.M28661
public import P.M64211
public import P.M15355

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.v477383
open w357961 w357961.w080701 w903466 v767560

section w727860

variable {X : Type} [MetricSpace X] [MulAction w328301 X] [IsIsometricSMul w328301 X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem w971902 {I J : Finset v642603} (hIJ : Disjoint I J) {T : w131897 → Γ}
    (hT : (w036615.v114596 I).Is T) {A : w131897 → G} (hA : w369767 A) (w662867 : DependsOn A (J : Set v642603))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : w328301} (w772462 : Renaming ς.1 (I ∪ J)) (w547452 : w205776 ς T = T)
    (w761197 : w205776 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : w964890 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : w328301} (hg : w205776 g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, w260019, hg₁⟩ := w103652.w279507 hT hg
  obtain ⟨e, I₂, hd, he⟩ := w070184 I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have w007958 : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have w904662 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have w152904 : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨w260019, w007958⟩)
  have key := w103652.w639240 hIJ w007958 w904662 hT w662867 hι w772462 w761197 hu hδ (hg₁.conj w260019 he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, w152904]
    have h := dist_smul e (g • u) u
    rwa [w152904] at h
  rw [← e1]
  exact key

theorem w169652 {I J : Finset v642603} (hIJ : Disjoint I J) {T : w131897 → Γ}
    (hT : (w036615.v114596 I).Is T) {A : w131897 → G} (hA : w369767 A) (w662867 : DependsOn A (J : Set v642603))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : w328301} (w772462 : Renaming ς.1 (I ∪ J)) (w547452 : w205776 ς T = T)
    (w761197 : w205776 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : w964890 I u) (h : ς • u = u) : v050344 T u := by
  intro g hg
  have h0 := w971902 hIJ hT hA w662867 hι w772462 w547452 w761197 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end w727860

section w623087

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] [MulAction w328301 X] [IsIsometricSMul w328301 X]
  [SMulCommClass w328301 ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem w392287 {I J : Finset v642603} (hIJ : Disjoint I J) {T : w131897 → Γ}
    (hT : (w036615.v114596 I).Is T) {A : w131897 → G} (hA : w369767 A) (w662867 : DependsOn A (J : Set v642603))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : w328301} (w772462 : Renaming ς.1 (I ∪ J)) (w547452 : w205776 ς T = T)
    (w761197 : w205776 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : w964890 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (w831599 T u) ≤ 4 * δ := by
  let S : Subgroup w328301 :=
    { carrier := {g | w205776 g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [w205776, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : w328301)⟩
  obtain ⟨p, hp, hpu⟩ := v767560.w928693 (G := S) u (4 * δ) fun g =>
    w971902 hIJ hT hA w662867 hι w772462 w547452 w761197 hu hδ g.2
  have w859421 : p ∈ {y : X | v050344 T y} := fun g hg => hp ⟨g, hg⟩
  have hc := w140289 (X := X) T
  calc dist u (w831599 T u) ≤ dist u p := v767560.w655158 (hc.1.w014900 hc.2) u w859421
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end w623087

end w920300.v477383
