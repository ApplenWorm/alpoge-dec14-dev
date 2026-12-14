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

def w954241 (X : I → w613442 ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def v393366 [LT I] (T : w613442 → Prop) (X : I → w613442 ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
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
  | zero => simp [w315821]
  | succ q ih =>
    rw [w650756]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def w623087 : Prop := ∀ p : Fin n, w954241 fun c : Bool => X (cond c p.succ (v761359 X p.castSucc))

lemma w752718 (c : v393366 (fun _ => True) X) : w623087 X ↔ w954241 X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (w746758 X _).2 p (Fin.le_castSucc_iff.2 l) a
  have w207706 := (w746758 X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (v761359 X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e w207706 a f2 b (fun j _ => t j) j trivial
  exact (ih _ w207706 f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma w940150 (U : Fin (n + 1) → w613442 ⊕ Option Kv → F) : (∀ p, U p = X (v761359 X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, w315821, w650756], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [w650756]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype w613442] [Fintype Kv]

lemma w053546 {ι : Type} (u : Bool → w613442 ⊕ Option Kv → ι) :
    w646382 (10 ^ 6 * (card w613442 + card Kv + 2)) fun x => v777704 (w954241 fun c i => x (u c i)) :=
  w987486 (w550935 (w528417 _ _ _ _ (.v910903 (u true (.inr none))) (w528417 _ _ _ _ (.v910903 (u false (.inr none)))
    (w609473 (w831517 (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [w954241, v648205, *]

lemma w556234 : w646382 (10 ^ 7 * ((n + 1) * (card w613442 + card Kv + 1)))
    fun x : Fin (n + 1) × (w613442 ⊕ Option Kv) → F => v777704 (w623087 x.curry) := by
  let V := Fin (n + 1) × (w613442 ⊕ Option Kv)
  have x : ∀ p i, w843220 fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .v910903 _
  have u : ∀ p i, w843220 fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .v910903 _
  have start := w174327 (u 0) (x 0)
  have step := w624417 fun p : Fin n => w624417 fun i => w782360
    (w722664 (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (w722664 (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := w624417 fun p : Fin n =>
    w053546 (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine w550935 (w243959 (w782360 (w782360 start step) test) (fun x y => x (v761359 x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (v761359 x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (v761359 x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (w940150 ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma w465834 [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (w613442 ⊕ Option Kv) → F) → w654877,
    w646382 (10 ^ 7 * (card I * (card w613442 + card Kv + 1))) Φ ∧ (∀ x, w849728 (Φ x)) ∧
    ∀ x, v393366 (fun _ => True) x.curry → Φ x = v777704 (w954241 x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, w550935 (w609473 (w556234 (n := n)) (Prod.map o id)) (by rw [e]), fun _ => w849728.v777704 _,
    fun x c => w279204 ?_⟩
  refine (w752718 _ fun p q u l1 w079641 => c _ _ _ (o.strictMono l1) (o.strictMono w079641)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end w357961.v810778.w421218
