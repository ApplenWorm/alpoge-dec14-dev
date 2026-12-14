module
public import P.M58773
public import P.M88508

@[expose] public section

namespace w357961.v810778.w092135
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {ι κ A G Q J J' w613442 w221716 Kv : Type} {T s : ℕ}

lemma w625032 {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ w613442) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ w221716) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : w682678 y' = w682678 y := by
  have := w652516 (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def w786749 (e : J → J') (e' : w613442 → w221716) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) : J' × ((Bool ⊕ w221716) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : w613442 → w221716} {y y' : J × ((Bool ⊕ w613442) ⊕ Kv) → F}
lemma w245445 (he : e.Injective) (w681963 : e'.Injective) (j t) :
    w786749 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap w681963).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma w439265 {j} (h : w786749 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [w786749, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma w479501 {j} {k : w221716} (hk : ¬ ∃ a, e' a = k) : w786749 e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma w198842 (he : e.Injective) (w681963 : e'.Injective) (i j) :
    (∀ k, w786749 e e' y (e i, .inl (.inr k)) = w786749 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (w245445 he w681963 i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (w245445 he w681963 j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (w245445 he w681963 i (.inl (.inr a))).trans ((h a).trans (w245445 he w681963 j (.inl (.inr a))).symm)
  · rw [w479501 hk, w479501 hk]
private lemma w319371 (he : e.Injective) (w681963 : e'.Injective) : w682678 (w786749 e e' y) = w682678 y :=
  w625032 he (fun _ h => w439265 h) (fun j b => w245445 he w681963 j (.inl (.inl b)))
    (fun j k => w245445 he w681963 j (.inr k)) (w198842 he w681963)
end

lemma w207406 {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, w843220 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : w777142 1 0 1 f g := by
  have hl : w843220 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, v777704 (x c (.inr ()) = 0), r, by simp,
    w379299.v807956 (w722664 hl hl hl fun a _ _ => a = 0), fun x => w849728.v227210 fun _ => w849728.v777704 _, hr, fun x => ?_⟩
  have e : ∀ u : v188849 T → Unit → F, (∏ c, v777704 (u c () = 0) : w654877) = v777704 (u = 0) := fun u => by
    rw [w781523]
    exact w279204 ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, w967944, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype w613442] [Fintype w221716]

lemma w562442 (w513829 : card J ≤ card J') (hK : card w613442 ≤ card w221716) :
    w777142 1 0 1 (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q) (J := J') (w613442 := w221716) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w513829
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine w207406 (fun z (qp : Q × J' × ((Bool ⊕ w221716) ⊕ Kv)) => w786749 e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => w046022 _ _ _) fun x => ?_
  simp only [w034797, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (w319371 e.injective e'.injective).symm

lemma w641511 (w513829 : card J ≤ card J') :
    w777142 1 0 1 (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv)) (w362597 (J := J') (w613442 := w613442) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w513829
  refine w207406 (fun z (p : J' × ((Bool ⊕ w613442) ⊕ Kv)) => w786749 e id (fun p => z (.inl p)) p)
    (fun _ => w046022 _ _ _) fun x => ?_
  simp only [w362597, Sum.elim_inl]
  symm
  refine w625032 (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => w245445 (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => w245445 (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => w198842 (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := w439265 (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def w398963 (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma w852388 [Fintype A] [Fintype G] {f : (ι → F) → w654877} {g : (κ → F) → w654877} {L : (ι ⊕ A → F) → w654877}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : w516496 s L) (sg : ∀ x, w849728 (L x)) (hr : ∀ n k, w843220 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    w777142 (card Q * s) 0 (card Q * card A) (fun x : v188849 T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : v188849 T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (w398963 q (z c)), fun w w770129 => r (w398963 w770129.1.1 w) w770129.1.2 w770129.2,
    by simp, w379299.v807956 (w613196 (Φ := fun q w => L (w398963 q w)) fun q => w987486 (w609473 hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => w849728.v227210 fun _ => w849728.v227210 fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (w763400 (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (w058609 fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← w763400]
    refine sum_congr rfl fun u _ => ?_
    simp only [w398963, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end w357961.v810778.w092135
