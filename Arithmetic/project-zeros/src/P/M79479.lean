module
public import P.M42866
public import P.M81318
public import P.M84813
public import P.M01722
public import P.M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w147515
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w459819 (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem w452350 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, ∀ j : Fin F.M,
    ∃ Ê : w131897 → w778835 E.w.D (E.P ^ (2 * F.r)),
      w369767 (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω))) ∧
      v780494 (fun ω => Ê ω ≠ E.v163401 (2 * F.r) (E.w947723 F.X (F.w220291 j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, w845738⟩ := w048108 (L := L)
  obtain ⟨c₂, w734784⟩ := w753741 (L := L)
  obtain ⟨c₃, w363919⟩ := w641658 (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, w910240, -, -⟩ := w363919 E (v364617.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (w910240 F.q₁ (by simp)).2.1
  let e : w778835 E.w.D F.q × (Fin F.M → w778835 E.w.D F.q₁) ≃
      w778835 E.w.D F.q₁ × (w778835 E.w.D F.q × ({i : Fin F.M // i ≠ j} → w778835 E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => w778835 E.w.D F.q₁)).trans
      (w459819 _ _ _)
  have w014727 : w369767 (fun ω => (F.w220291 j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω))) := w063112.w523873 F.w405995 e
  obtain ⟨w651553, w396584, w668570⟩ := w845738 E (v364617.mono (by simp) hE) (2 * F.r) F.q₁ (F.w220291 j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω)) w014727 hs₁
  let e₂ : w778835 E.w.D F.q₁ × (w778835 E.w.D F.q × ({i : Fin F.M // i ≠ j} → w778835 E.w.D F.q₁)) ≃
      (w778835 E.w.D F.q × w778835 E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → w778835 E.w.D F.q₁) :=
    (w459819 _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have w178535 : w369767 (fun ω => (F.X ω, F.w220291 j ω)) :=
    w063112.w812984 (E := fun ω => (F.X ω, F.w220291 j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω) (w063112.w523873 w014727 e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have w658671 := (w734784 E (v364617.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.w220291 j) w178535 hq).2
  let κ : w778835 E.w.D F.q × ({i : Fin F.M // i ≠ j} → w778835 E.w.D F.q₁) → w778835 E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => w651553 ω + E.v163401 (2 * F.r) F.X ω) = fun ω => w651553 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact w605544.w007417 E (2 * F.r) F.X ω d
  refine ⟨fun ω => w651553 ω + E.v163401 (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := w369767.w153800 (E := w651553) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω)) w396584 κ
    have h2 : w369767 (v908891 (fun ω => w651553 ω + E.v163401 (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω))) := by
      rw [hres]
      exact h1
    exact w063112.w523873 h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.w282656.le
    refine (w357961.w080701.v724198.w268309 (B := fun ω => w651553 ω ≠ E.v163401 (2 * F.r) (F.w220291 j) ω)
      (C := fun ω => E.v163401 (2 * F.r) (E.w947723 F.X (F.w220291 j)) ω ≠
        E.v163401 (2 * F.r) F.X ω + E.v163401 (2 * F.r) (F.w220291 j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [w668570, w658671]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end w920300.w541013.w147515

end
