module
public import P.M24467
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

namespace w920300.v193216.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def w251551 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem w544586 (n m : ℕ) [NeZero n] [NeZero m] : v527728 (w251551 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // w251551 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [w251551]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [w251551] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def w805379 (lam c : ℝ≥0) (F : ∀ α, w889322 w (ZMod (q α))) (G : ∀ α, w889322 w (ZMod (q' α))) (α : σ) :
    w889322 w (ZMod (q α) × ZMod (q' α)) :=
  w062687 lam Prod.snd
    (add (v663963 (w251551 (q α) (q' α)) (w544586 (q α) (q' α)) (F α))
      (v663963 Prod.snd w650351 (w889322.smul c (G α))))

private theorem w378390 (lam c : ℝ≥0) (F : ∀ α, w889322 w (ZMod (q α))) (G : ∀ α, w889322 w (ZMod (q' α)))
    (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : w369767 V) :
    (w995514 lam c (w889322.v361912 F) (w889322.v361912 G)).Y V =
      (v663963 (w750526 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (v477383.w546029 _)
        (w889322.v361912 (w805379 lam c F G))).Y V := by
  have hW : w369767 fun o α => ((V o).1 α, (V o).2 α) := w063112.w523873 hV w750526
  obtain ⟨w527015, w603770⟩ := w834876.1 hW
  have hU : w369767 fun o α => (V o).2 α := w063112.w949131 (E := fun o => (V o).1) hV
  obtain ⟨w079495, w969483⟩ := w834876.1 hU
  have hS : ∀ α, w369767 fun o => w251551 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    w723595 (w544586 (q α) (q' α)) _ (w527015 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (w251551 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono ((G α).fix _ (w079495 α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (w079495 α)⟩
  have hu : ∀ α, w851296 w.A.tow058570 (fun o => (V o).2 α) ∈
      w816920 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨v050344.mono (w866599 (w079495 α).1) (fun ω ω' h => congrArg Prod.snd h), w521421 _ (w079495 α).1⟩
  have hC := fun α => w471628 w.A (fun o => ((V o).1 α, (V o).2 α))
  have w963781 : w851296 w.A.tow058570 (fun o => (V o).2) =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun o => (V o).2 α) :=
    (w950493 w.A w969483 fun α => (w079495 α).1).symm
  show ((w381257 Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • w381257 Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • w851296 w.A.tow058570 (fun o => (V o).2)) = _
  rw [w963781, w080701.w024786, w080701.w024786,
    (w734171 w.A w603770 ha fun α => (hC α).smul c _ (hg α)).2,
    (w734171 w.A w603770 (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem w797451 (lam c : ℝ≥0) {F H : ∀ α, w889322 w (ZMod (q α))} {G : ∀ α, w889322 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : w131897 → ZMod (q α)) (X' : w131897 → ZMod (q' α)), w369767 (fun o => (Z o, X' o)) →
      dist (w831599 Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • w851296 w.A.tow058570 X')) ((H α).Y Z) ≤ e α) :
    w623087 (push (w995514 lam c (w889322.v361912 F) (w889322.v361912 G))) (w889322.v361912 H) (√(∑ α, e α ^ 2)) := by
  have w489992 : ∀ X : w131897 → (∀ α, ZMod (q α)), w369767 X →
      (push (w995514 lam c (w889322.v361912 F) (w889322.v361912 G))).Y X =
        (w889322.v361912 fun α => push (w805379 lam c F G α)).Y X := by
    intro X hX
    rw [← w373455 (w805379 lam c F G) X hX]
    show w085893 _ X = w085893 _ X
    unfold w085893
    split_ifs with hU
    · rw [w378390 lam c F G _ hU.choose_spec]
    · rfl
  have w752278 : ∀ α, w623087 (push (w805379 lam c F G α)) (H α) (e α) := by
    intro α Z w512847
    obtain ⟨X', hX', w418712⟩ := w264918 (ZMod (q' α)) w512847.1
    have w437781 : w369767 (v908891 Z X') := w250976.2 ⟨w512847, hX', w418712.symm⟩
    rw [w870069 _ Z X' w437781]
    exact h α Z X' w437781
  intro X hX
  rw [w489992 X hX]
  exact w623087.v361912 w752278 X hX

end w920300.v193216.w523470
