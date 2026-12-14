module

public import P.M48366
public import P.M08298
import P.M59365
import P.M21759
import P.M62551
import P.M68071
import P.M89781
import P.M17797
import P.M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w890869 (q q' : ℕ) [NeZero q] [NeZero q'] :
    v527728 fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w829302 {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, w131897 → Γ α} (hW : w380137 W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, v050344 (W α) (u α) ∧ (u α).v463997 = 0) (w573381 : ∀ α, v050344 (W α) (v α) ∧ (v α).v463997 = 0) :
    w381257 Finset.univ u ⊞₂ w381257 Finset.univ v = w381257 Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, w848504 {y : w.A.M.F | v050344 (W α) y ∧ y.v463997 = 0} := fun α =>
    { zero := ⟨(w140289 (W α)).1.zero, w560912.w745794⟩
      smul := fun c x hx => ⟨(w140289 (W α)).1.smul c x hx.1, by rw [w560912.w064075, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(w140289 (W α)).1.box x hx.1 y hy.1, by rw [w560912.w115079, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : w131897 => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (v780494 fun ω => (fun α => W α ω) = c ∧ (fun _ : w131897 => ()) ω = z) = v780494 fun ω => (fun α => W α ω) = c :=
      w063112.w262259 (fun ω => by simp)
    have h2 : (v780494 fun ω : w131897 => (fun _ : w131897 => ()) ω = z) = 1 :=
      w063112.w147101 (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := w890687 (W := w.A.tow058570) (Z' := fun _ : w131897 => ()) hW hI hK
    (fun α x hx => ⟨w518011 hx.2, hx.1⟩) (x := u) (x' := v) hu w573381 (y := 0) (y' := 0)
    ((w140289 _).1.zero) ((w140289 _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w774333 {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, w889322 w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : w131897 → ∀ α, Γ α) (hV : w369767 V)
    (hφ : w380137 fun α o => φ α (V o α)) :
    (w889322.v361912 fun α => w062687 ρ (φ α) (K α)).Y V =
      (w889322.v361912 K).Y V ⊞₂ ρ • w851296 w.A.tow058570 (fun o α => φ α (V o α)) := by
  obtain ⟨w841965, w021286⟩ := (w834876 (E := fun α o => V o α)).1 hV
  have w646524 : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← w883580.w950493 w.A hφ w646524, w080701.w024786]
  show w381257 Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ α (V o α)) = _
  rw [← w829302 (W := fun α o => V o α) w021286 hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (w841965 α), (K α).mean _ (w841965 α)⟩
  · intro α
    refine ⟨(w140289 _).1.smul ρ _ (v050344.mono (w866599 (w646524 α)) (w063112.w733382 _ _)), ?_⟩
    rw [w560912.w064075, w521421 _ (w646524 α), mul_zero]

end Pi

section Split

def w101300 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : w889322 w (ZMod q)) : w889322 w (ZMod q × ZMod q') :=
  w062687 θ Prod.snd (v663963 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (w890869 q q') F)

def w765570 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : w889322 w (ZMod q)) : w889322 w (ZMod q × ZMod q') :=
  w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w101300 (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w626645 (θ : ℝ≥0) {F G : ∀ α, w889322 w (ZMod (q α))} {H : ∀ α, w889322 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : w131897 → ZMod (q α)) (X' : w131897 → ZMod (q' α)), w369767 (fun o => (Z o, X' o)) →
      dist (v036057 w.A.tow058570 θ (v036057 w.A.tow058570 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂
          (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X') ⊞₂
          θ • w851296 w.A.tow058570 Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    w623087 (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' (w889322.v361912 F)))))
      (w889322.box (w889322.v361912 G) (w889322.v361912 H)) (√(∑ α, e α ^ 2)) := by
  have hN : w623087 (w889322.v361912 fun α => w765570 (q' := q' α) θ (F α)) (w889322.v361912 fun α => w889322.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    w623087.v361912 fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have w448513 : w369767 fun o => w750526 (V o) := w723595 (v477383.w546029 w750526) V hV
  obtain ⟨w841485, w603770⟩ := (w834876 (E := fun α o => w750526 (V o) α)).1 w448513
  have w512847 : w369767 fun o => (V o).1 := w723595 v477383.w668252 V hV
  have hX : w369767 fun o => (V o).2 := w723595 v477383.w650351 V hV
  obtain ⟨w410157, w222497⟩ := (w834876 (E := fun α o => (V o).1 α)).1 w512847
  obtain ⟨w111153, w598021⟩ := (w834876 (E := fun α o => (V o).2 α)).1 hX
  have w475049 : (w889322.box (w889322.v361912 G) (w889322.v361912 H)).Y V =
      (w889322.v361912 fun α => w889322.box (G α) (H α)).Y (fun o => w750526 (V o)) := by
    show w381257 Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      w381257 Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [w829302 (W := fun α o => w750526 (V o) α) w603770 w448513.1]
    · rfl
    · exact fun α => ⟨v050344.mono ((G α).fix _ (w410157 α))
        (w063112.w733382 (fun o => w750526 (V o) α) Prod.fst), (G α).mean _ (w410157 α)⟩
    · exact fun α => ⟨v050344.mono ((H α).fix _ (w111153 α))
        (w063112.w733382 (fun o => w750526 (V o) α) Prod.snd), (H α).mean _ (w111153 α)⟩
  have w456038 : (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' (w889322.v361912 F))))).Y V =
      (w889322.v361912 fun α => w765570 (q' := q' α) θ (F α)).Y (fun o => w750526 (V o)) := by
    rw [show (w889322.v361912 fun α => w765570 (q' := q' α) θ (F α)) =
      w889322.v361912 fun α => w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w101300 (q' := q' α) θ (F α)))) from rfl,
      ← w438825 θ _ _ w448513]
    show v036057 w.A.tow058570 θ _ = v036057 w.A.tow058570 θ _
    congr 1
    rw [w774333 _ (fun α => Prod.fst) θ _ w448513 w222497]
    show (v815277 2 Prod.fst Prod.snd (w607383 θ q' (w889322.v361912 F))).Y V ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).1) = _
    congr 1
    rw [show (w889322.v361912 fun α => v815277 2 Prod.fst Prod.snd (w101300 (q' := q' α) θ (F α))) =
      w889322.v361912 fun α => w145985 2 (w062687 2 Prod.snd (w062687 2 Prod.fst (w101300 (q' := q' α) θ (F α)))) from rfl,
      ← w438825 2 _ _ w448513]
    show v036057 w.A.tow058570 2 _ = v036057 w.A.tow058570 2 _
    congr 1
    rw [w774333 _ (fun α => Prod.snd) 2 _ w448513 w598021, w774333 _ (fun α => Prod.fst) 2 _ w448513 w222497,
      show (w889322.v361912 fun α => w101300 (q' := q' α) θ (F α)) = w889322.v361912 fun α => w062687 θ Prod.snd
        (v663963 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (w890869 (q α) (q' α)) (F α)) from rfl,
      w774333 _ (fun α => Prod.snd) θ _ w448513 w598021]
    rfl
  rw [w456038, w475049]
  exact hN _ w448513

end Split

end w920300.w450190
