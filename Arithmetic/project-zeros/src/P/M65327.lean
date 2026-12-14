module

public import P.M51188
import P.M47067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

def o₁ (sc : w816080) : ℝ := w648824.v670591 sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w858600 (h η : ℝ) (P : σ → w189047) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).w321324 h η

def w161837 (θ : ℝ≥0) (P : σ → w189047) : σ → w189047 := fun α j k => P α j k - θ

def w391350 (θ : ℝ≥0) (P : σ → w189047) : σ → w189047 := fun α j k => min (P α j k) θ

def w773381 (c : ℝ≥0) (P : σ → w189047) : σ → w189047 := fun α j k => c * P α j k

def v915932 (P : σ → w189047) (α : σ) : Prop := ∀ j k, P α j k = 0

def w559859 (P : σ → w189047) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if v915932 P α then q₂ α else q α

def w480794 (P : σ → w189047) {q q₂ : σ → ℕ} (V : Box (w559859 P q q₂) × Box q) : Box q := fun α =>
  if v915932 P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace w891121

theorem w544846 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : v527728 f) : v527728 fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem w709110 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : v527728 f) : v527728 fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def w272373 (P : σ → w189047) (q q₂ : σ → ℕ) (α : σ) : ZMod (w559859 P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun w085426 => if v915932 P α then w085426.2 else ((w085426.1.val : ℕ) : ZMod (q α))

theorem w860726 (P : σ → w189047) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (w559859 P q q₂ α)] (α : σ) : v527728 (w272373 P q q₂ α) := by
  by_cases h : v915932 P α
  · have e : w272373 P q q₂ α = Prod.snd := by
      funext w085426
      simp only [w272373, if_pos h]
    rw [e]
    exact v477383.w650351
  · have hq : w559859 P q q₂ α = q α := if_neg h
    have e : w272373 P q q₂ α = fun w085426 => ((w085426.1.val : ℕ) : ZMod (q α)) := by
      funext w085426
      simp only [w272373, if_neg h]
    have hb : Function.Bijective fun a : ZMod (w559859 P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact w709110 (f := Prod.fst) hb v477383.w668252

end w891121

theorem w577846 (P : σ → w189047) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (w559859 P q q₂ α)] : v527728 (w480794 (q := q) (q₂ := q₂) P) :=
  w891121.w544846
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (w559859 P q q₂ α)) fun α => ZMod (q α)).symm
    (w161426 (f := fun α => w891121.w272373 P q q₂ α) fun α => w891121.w860726 P q q₂ α)

def w577994 {w : w883580.w178017} (P : σ → w189047) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (w559859 P q q₂ α)] (y : w889322 w (Box q)) :
    w889322 w (Box (w559859 P q q₂)) :=
  push (v663963 (w480794 P) (w577846 P) y)

def w865886 {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem w230651 {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : v527728 (w865886 d (q := q)) := by
  have hi : Function.Injective (w865886 d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [w865886, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [w865886, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (w865886 d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [w865886, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [w865886, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact v477383.w546029 (Equiv.ofBijective _ ⟨hi, hs⟩)

def w505920 {w : w883580.w178017} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : w889322 w (Box q)) :
    w889322 w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (v663963 (w865886 d) (w230651 d) y)

def w126839 (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem w018798 (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : v527728 (w126839 N (q := q)) := by
  have hi : Function.Injective (w126839 N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (w126839 N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact v477383.w546029 (Equiv.ofBijective _ ⟨hi, hs⟩)

def w486739 {w : w883580.w178017} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : w889322 w (Box q)) :
    w889322 w (Box fun p : Fin N × σ => q p.2) :=
  v663963 (w126839 N) (w018798 N) (w889322.v361912 fun _ : Fin N => y)

end w920300.w502244
