module

public import P.M88266
public import P.M77173
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace w357961.v810778.w421218
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {I I' w613442 Kv : Type} {n : ℕ}

def w954241 (X : I → w613442 ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def v393366 [LT I] (T : w613442 → Prop) (X : I → w613442 ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def v761359 (X : Fin (n + 1) → w613442 ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → w613442 ⊕ Option Kv → F)

lemma w315821 : v761359 X 0 = 0 := rfl
lemma w650756 (p : Fin n) :
    v761359 X p.succ = if X p.succ (.inr none) = 1 then p.succ else v761359 X p.castSucc := rfl

lemma w746758 (q : Fin (n + 1)) :
    v761359 X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ v761359 X q ∧ X (v761359 X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [w315821, Fin.le_zero_iff]
  | succ q ih =>
    rw [w650756]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def w623087 : Prop := ∀ p : Fin n, w954241 fun c : Bool => X (cond c p.succ (v761359 X p.castSucc))

lemma w752718 (c : v393366 (fun _ => True) X) : w623087 X ↔ w954241 X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨w618899, hl⟩ := (w746758 X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (w746758 X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (v761359 X q.castSucc) (.inl t) :=
      w618899.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p w618899 hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma w940150 (U : Fin (n + 1) → w613442 ⊕ Option Kv → F) :
    (∀ p, U p = X (v761359 X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, w650756, w315821], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [w650756]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype w613442] [Fintype Kv]

lemma w053546 {ι : Type} (u : Bool → w613442 ⊕ Option Kv → ι) :
    w646382 (10 ^ 6 * (card w613442 + card Kv + 2)) fun x => v777704 (w954241 fun c i => x (u c i)) := by
  refine w550935 (w987486 (w528417 _ _ _ _ (w843220.v910903 (u true (.inr none))) <|
    w528417 _ _ _ _ (w843220.v910903 (u false (.inr none))) <|
    w609473 (w831517 (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [w954241, v648205]

lemma w556234 : w646382 (10 ^ 7 * ((n + 1) * (card w613442 + card Kv + 1)))
    fun x : Fin (n + 1) × (w613442 ⊕ Option Kv) → F => v777704 (w623087 x.curry) := by
  refine w550935 (w243959 (B := Fin (n + 1) × (w613442 ⊕ Option Kv))
    (w782360 (w782360 (w174327 (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _) (w624417 fun p : Fin n => w624417 fun i =>
        w782360 (w722664 (w843220.v910903 (.inl (p.succ, .inr none))) (w843220.v910903 (.inr (p.succ, i)))
          (w843220.v910903 (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (w722664 (w843220.v910903 (.inl (p.succ, .inr none))) (w843220.v910903 (.inr (p.succ, i)))
          (w843220.v910903 (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (w624417 fun p : Fin n => w053546 fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (v761359 x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := w940150 x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [w954241] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [w954241] using h p⟩
  · simp
    nlinarith

lemma w465834 [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (w613442 ⊕ Option Kv) → F) → w654877,
    w646382 (10 ^ 7 * (card I * (card w613442 + card Kv + 1))) Φ ∧ (∀ x, w849728 (Φ x)) ∧
    ∀ x, v393366 (fun _ => True) x.curry → Φ x = v777704 (w954241 x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, w609473 w556234 (Prod.map o id), fun _ => w849728.v777704 _,
    fun x hx => w279204 ?_⟩
  exact (w752718 (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end w357961.v810778.w421218
