module
public import P.M48366
public import P.M08298
public import P.M21759
public import P.M59365
public import P.M70864
public import P.M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def v411556 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 + ((p.2.val : ℕ) : ZMod n)

private theorem w387990 (n m : ℕ) [NeZero n] [NeZero m] : v527728 (v411556 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // v411556 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp [v411556]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [v411556] at h
        apply Subtype.ext
        apply Prod.ext
        · show c - ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def w805379 (θ : ℝ≥0) (F : ∀ α, w889322 w (ZMod (q α))) (α : σ) : w889322 w (ZMod (q α) × ZMod (q' α)) :=
  v815277 2 Prod.fst Prod.snd
    (w062687 θ Prod.snd (v663963 (v411556 (q α) (q' α)) (w387990 (q α) (q' α)) (F α)))

private theorem w609791 (θ : ℝ≥0) (F : ∀ α, w889322 w (ZMod (q α)))
    (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : w369767 V) :
    (v815277 2 Prod.fst Prod.snd (w607383 θ q' (w889322.v361912 F))).Y V =
      (v663963 (w750526 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (v477383.w546029 _)
        (w889322.v361912 (w805379 θ F))).Y V := by
  have hW : w369767 fun o α => ((V o).1 α, (V o).2 α) := w063112.w523873 hV w750526
  obtain ⟨w527015, w603770⟩ := w834876.1 hW
  have hX : w369767 fun o α => (V o).1 α := w063112.w812984 (E' := fun o => (V o).2) hV
  have hU : w369767 fun o α => (V o).2 α := w063112.w949131 (E := fun o => (V o).1) hV
  obtain ⟨w815779, w598021⟩ := w834876.1 hX
  obtain ⟨w079495, w969483⟩ := w834876.1 hU
  have hS : ∀ α, w369767 fun o => v411556 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    w723595 (w387990 (q α) (q' α)) _ (w527015 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α))) ∈
      w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (v411556 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hu : ∀ α, w851296 w.A.tow058570 (fun o => (V o).2 α) ∈
      w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono (w866599 (w079495 α).1) (fun ω ω' h => congrArg Prod.snd h), w521421 _ (w079495 α).1⟩
  have hx : ∀ α, w851296 w.A.tow058570 (fun o => (V o).1 α) ∈
      w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono (w866599 (w815779 α).1) (fun ω ω' h => congrArg Prod.fst h), w521421 _ (w815779 α).1⟩
  have hC := fun α => w471628 w.A (fun o => ((V o).1 α, (V o).2 α))
  have w963781 : w851296 w.A.tow058570 (fun o => (V o).2) =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun o => (V o).2 α) :=
    (w950493 w.A w969483 fun α => (w079495 α).1).symm
  have w783819 : w851296 w.A.tow058570 (fun o => (V o).1) =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun o => (V o).1 α) :=
    (w950493 w.A w598021 fun α => (w815779 α).1).symm
  have hP : w369767 fun o => w750526 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)) (V o) := hW
  show v036057 w.A.tow058570 2 _ = (w889322.v361912 fun α => w145985 2 _).Y _
  rw [← w438825 2 _ _ hP]
  show v036057 w.A.tow058570 2 _ = v036057 w.A.tow058570 2 _
  congr 1
  show ((w381257 Finset.univ (fun α => (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α)))) ⊞₂
      θ • w851296 w.A.tow058570 (fun o => (V o).2)) ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1)) ⊞₂
      (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).2) = _
  rw [w963781, w783819, w080701.w024786, w080701.w024786, w080701.w024786,
    (w734171 w.A w603770 ha fun α => (hC α).smul θ _ (hu α)).2,
    (w734171 w.A w603770 (fun α => (hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α)))
      fun α => (hC α).smul 2 _ (hx α)).2,
    (w734171 w.A w603770 (fun α => (hC α).box _ ((hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α))) _
      ((hC α).smul 2 _ (hx α))) fun α => (hC α).smul 2 _ (hu α)).2]
  rfl

theorem w826789 (θ : ℝ≥0) {F G : ∀ α, w889322 w (ZMod (q α))} {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : w131897 → ZMod (q α)) (X' : w131897 → ZMod (q' α)), w369767 (fun o => (Z o, X' o)) →
      dist (w831599 Z (v036057 w.A.tow058570 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂
          (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X'))) ((G α).Y Z) ≤ e α) :
    w623087 (w792382 θ q' (w889322.v361912 F)) (w889322.v361912 G) (√(∑ α, e α ^ 2)) := by
  have w489992 : ∀ X : w131897 → (∀ α, ZMod (q α)), w369767 X →
      (w792382 θ q' (w889322.v361912 F)).Y X = (w889322.v361912 fun α => push (w805379 (q' := q') θ F α)).Y X := by
    intro X hX
    rw [← w373455 (w805379 (q' := q') θ F) X hX]
    show w085893 _ X = w085893 _ X
    unfold w085893
    split_ifs with hU
    · rw [w609791 θ F _ hU.choose_spec]
    · rfl
  have w752278 : ∀ α, w623087 (push (w805379 (q' := q') θ F α)) (G α) (e α) := by
    intro α Z w512847
    obtain ⟨X', hX', w418712⟩ := w264918 (ZMod (q' α)) w512847.1
    have w437781 : w369767 (v908891 Z X') := w250976.2 ⟨w512847, hX', w418712.symm⟩
    rw [w870069 _ Z X' w437781]
    exact h α Z X' w437781
  intro X hX
  rw [w489992 X hX]
  exact w623087.v361912 w752278 X hX

end w920300.w648824.w523470
