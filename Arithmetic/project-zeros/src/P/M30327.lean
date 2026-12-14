module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M82874
public import P.M81307
public import P.M23301
public import P.M03106
public import P.M70864
public import P.M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w302344

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w357961.w080701.w063112

private theorem w642859 {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, w131897 → Γ α}
    (hY : w380137 Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, w131897 → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : w380137 X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.w731748
  let I' : κ → Finset v642603 := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : w380137 fun k => w205776 g (X k) := by
    refine w902886 (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have w000881 : Loc fun ω => ∀ k, X k ω = c k := (Loc.v361912 hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, w205776 g (X k) ω = c k) = w205776 g (fun ω => ∀ k, X k ω = c k) from rfl,
    w428642 g w000881] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => w205776 g (X k) ω = c k) = w205776 g (fun ω => X k ω = c k) from rfl]
  exact w428642 g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem w192830 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    [DecidableEq σ] (e : w561867 Pl w776805 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) (B' : w131897 → Box Q) (Z : w131897 → Box N) (w182151 : w369767 (v908891 B' Z)) :
    w530770 ((w479061 e J u).Y (fun o => w961946 (B' o) (Z o))) (w851296 w.A.tow058570 B') =
      ∑ π, w530770 ((w479061 w567058.w581582 (fun i => J (w567058.w109165 e π i)) u).Y
          (fun o => w961946 (fun i => B' o (w567058.w109165 e π i)) (fun i => Z o (w567058.w109165 e π i))))
          (w851296 w.A.tow058570 fun o i => B' o (w567058.w109165 e π i)) +
        ∑ i : w776805, w530770 ((J (e (Sum.inr i))).Y (fun o => w961946 (B' o) (Z o) (e (Sum.inr i))))
          (w851296 w.A.tow058570 fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : w131897 → Box Q := fun o => w961946 (B' o) (Z o) with w885043
  have hV : w369767 V := v477383.w723595 (w876560 (Q := Q) (N := N)) _ w182151
  have hS : w369767 fun o => e.w381272 u (V o) := v477383.w723595 (e.w259327 u) _ hV
  set w220291 : ∀ α, w131897 → ZMod (Q α) := fun α o => e.w381272 u (V o) α with hXs
  have w000656 := w834876.1 (show w369767 fun ω α => w220291 α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (w220291 α) with w099048
  have w254376 : ∀ α, w521195 (x α) ∧ v050344 (w220291 α) (x α) := fun α =>
    ⟨w518011 ((J α).mean _ (w000656.1 α)), (J α).fix _ (w000656.1 α)⟩
  obtain ⟨𝒦, w209780, w647264, -⟩ := w525773 w000656.2 w254376
  have w441161 : (w479061 e J u).Y V = w381257 Finset.univ x := rfl
  let w683382 : Pl ⊕ w776805 → w.A.M.F := fun k =>
    Sum.elim (fun π => w381257 Finset.univ fun i : Fin 2 => x (w567058.w109165 e π i)) (fun i => x (e (Sum.inr i))) k
  have w274061 : ∀ k, w683382 k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact w209780.w298875 fun i _ => w647264 _
    | inr i => exact w647264 _
  have hreg : w381257 Finset.univ x = w381257 Finset.univ w683382 := by
    refine w209780.w159539 (fun α _ => w647264 α) (fun k _ => w274061 k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [w683382, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [w209780.w667358 hz fun i _ => w647264 _]
    rfl
  let w323562 : Pl ⊕ w776805 → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (w567058.w109165 e π i))) ×
      (∀ i : Fin 2, ZMod (N (w567058.w109165 e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let w975236 : ∀ k, w131897 → w323562 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (w567058.w109165 e π i)), (fun i => Z o (w567058.w109165 e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let w719322 : Pl ⊕ w776805 → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (w567058.w109165 e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let w760178 : ∀ k, w131897 → w719322 k := fun k => match k with
    | .inl π => fun o i => B' o (w567058.w109165 e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have w944191 : w369767 fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact w523873 w182151 f
  have hY := (w834876.1 w944191).2
  have w820612 : Loc (v908891 B' Z) := w182151.1
  have w809699 : ∀ k, w704569 (w975236 k) (v908891 B' Z) := by
    intro k ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (w567058.w109165 e π i)), (fun i => Z ω (w567058.w109165 e π i))) =
        ((fun i => B' ω' (w567058.w109165 e π i)), (fun i => Z ω' (w567058.w109165 e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have w962584 : ∀ k, Loc (w975236 k) := fun k => w820612.w966344 (w809699 k)
  have w123109 : w380137 w975236 := by
    refine w642859 hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) w975236 w962584 ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (w567058.w109165 e π i) = B' ω' (w567058.w109165 e π i) ∧
          Z ω (w567058.w109165 e π i) = Z ω' (w567058.w109165 e π i) := fun i => by
        have := h (w567058.w109165 e π i) (by simp [w567058.w109165])
        simpa using this
      show ((fun i => B' ω (w567058.w109165 e π i)), (fun i => Z ω (w567058.w109165 e π i))) =
        ((fun i => B' ω' (w567058.w109165 e π i)), (fun i => Z ω' (w567058.w109165 e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have w805949 : ∀ k, w704569 (w760178 k) (w975236 k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (w567058.w109165 e π i)), (fun i => Z ω (w567058.w109165 e π i))) =
        ((fun i => B' ω' (w567058.w109165 e π i)), (fun i => Z ω' (w567058.w109165 e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have w421561 : w380137 w760178 := w380137.w318014 w123109 w805949
  have w285518 : ∀ k, Loc (w760178 k) := fun k => (w962584 k).w966344 (w805949 k)
  have w768197 : w851296 w.A.tow058570 B' = w381257 Finset.univ fun k => w851296 w.A.tow058570 (w760178 k) := by
    rw [w883580.w950493 w.A w421561 w285518]
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have w949927 : ∀ π, ¬ e.w907039 (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have w085123 : ∀ i, ¬ e.w907039 (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have w673565 : ¬ w567058.w581582.w907039 (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have w829438 : ∀ π, (w479061 w567058.w581582 (fun i => J (w567058.w109165 e π i)) u).Y
      (fun o => w961946 (fun i => B' o (w567058.w109165 e π i)) (fun i => Z o (w567058.w109165 e π i))) =
      w683382 (Sum.inl π) := by
    intro π
    refine w660159 fun i _ => ?_
    show (J (w567058.w109165 e π i)).Y _ = (J (w567058.w109165 e π i)).Y (w220291 (w567058.w109165 e π i))
    congr 1
    funext o
    fin_cases i
    · exact (w561867.w449472 w567058.w581582 u _ ()).trans (w561867.w449472 e u (V o) π).symm
    · exact (w561867.w034583 w567058.w581582 u _ 1 w673565).trans
        (w561867.w034583 e u (V o) (e.lo π) (w949927 π)).symm
  have w847125 : ∀ i, (J (e (Sum.inr i))).Y (fun o => w961946 (B' o) (Z o) (e (Sum.inr i))) = w683382 (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (w220291 (e (Sum.inr i)))
    congr 1
    funext o
    exact (w561867.w034583 e u (V o) (e (Sum.inr i)) (w085123 i)).symm
  have w636878 : ∀ π, w369767 fun o => w961946 (fun i => B' o (w567058.w109165 e π i))
      (fun i => Z o (w567058.w109165 e π i)) := fun π =>
    v477383.w723595 (w876560 (Q := fun i => Q (w567058.w109165 e π i))
      (N := fun i => N (w567058.w109165 e π i))) _ (w567058.w988908 e w182151 π)
  have w021286 := (w834876.1 (show w369767 fun ω α => V ω α from hV)).1
  have hx : ∀ k, (w683382 k).v463997 = 0 ∧ w080701.v050344 (w975236 k) (w683382 k) := by
    intro k
    cases k with
    | inl π =>
      rw [← w829438 π]
      refine ⟨w889322.mean _ _ (w636878 π), (w889322.fix _ _ (w636878 π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (w567058.w109165 e π i)), (fun i => Z ω (w567058.w109165 e π i))) =
        ((fun i => B' ω' (w567058.w109165 e π i)), (fun i => Z ω' (w567058.w109165 e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show w961946 _ _ = w961946 _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← w847125 i]
      refine ⟨w889322.mean _ _ (w021286 _), (w889322.fix _ _ (w021286 _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show w961946 (B' ω) (Z ω) (e (Sum.inr i)) = w961946 (B' ω') (Z ω') (e (Sum.inr i))
      simp only [w961946, h'.1, h'.2]
  have hy : ∀ k, (w851296 w.A.tow058570 (w760178 k)).v463997 = 0 ∧ w080701.v050344 (w975236 k) (w851296 w.A.tow058570 (w760178 k)) :=
    fun k => ⟨(w.A.tow058570.w292090 (w437213 (w285518 k))).1, (w866599 (w285518 k)).mono (w805949 k)⟩
  obtain ⟨-, -, hip⟩ := w883580.w154686 w123109 hx hy
  rw [w441161, hreg, w768197, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [w829438 π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [w847125 i]; rfl

end w920300.w302344
