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
  refine (w652516 (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def w786749 (e : J → J') (e' : w613442 → w221716) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) : J' × ((Bool ⊕ w221716) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : w613442 → w221716} {y y' : J × ((Bool ⊕ w613442) ⊕ Kv) → F}
lemma w245445 (he : e.Injective) (w681963 : e'.Injective) (j t) :
    w786749 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap w681963).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma w439265 {j} (h : w786749 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [w786749, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma w198842 (he : e.Injective) (w681963 : e'.Injective) (i j) :
    (∀ k, w786749 e e' y (e i, .inl (.inr k)) = w786749 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (w245445 he w681963 i (.inl (.inr k))).symm.trans ((h _).trans (w245445 he w681963 j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (w245445 he w681963 i (.inl (.inr t))).trans ((h _).trans (w245445 he w681963 j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) i, w786749 e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma w207406 {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, w843220 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : w777142 1 0 1 f g := by
  have z : w843220 fun x : ι ⊕ Unit → F => x (.inr ()) := .v910903 _
  refine ⟨Unit, inferInstance, _, r, by simp, w379299.v807956 (w722664 z z z fun a _ _ => a = 0),
    fun x => w849728.v227210 fun _ => w849728.v777704 _, hr, fun x => ?_⟩
  refine (h x).trans ((w967944 (0 : v188849 T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [w781523]
  exact congrArg (· * _) (w279204 (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype w613442] [Fintype w221716]

lemma w562442 (w513829 : card J ≤ card J') (hK : card w613442 ≤ card w221716) :
    w777142 1 0 1 (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q) (J := J') (w613442 := w221716) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w513829
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine w207406 (fun x p => w786749 e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => w046022 _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (w625032 (y' := w786749 e e' fun o => x g (q, o)) e.injective (fun j => w439265) ?_ ?_ ?_).symm
  · exact fun j b => w245445 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => w245445 e.injective e'.injective j (.inr k)
  · exact w198842 e.injective e'.injective

lemma w641511 (w513829 : card J ≤ card J') :
    w777142 1 0 1 (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv)) (w362597 (J := J') (w613442 := w613442) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w513829
  have he := e.injective
  have hi : Function.Injective (id : w613442 → w613442) := Function.injective_id
  refine w207406 (fun x => w786749 e id fun o => x (.inl o)) (fun p => w046022 _ _ _) fun x => ?_
  refine (w625032 (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := w439265 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => w245445 he hi j.2 (.inl (.inl b))
  · exact fun j k => w245445 he hi j.2 (.inr k)
  · exact fun i j => w198842 (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma w852388 [Fintype A] [Fintype G] {f : (ι → F) → w654877} {g : (κ → F) → w654877} {L : (ι ⊕ A → F) → w654877}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : w516496 s L) (sg : ∀ x, w849728 (L x)) (hr : ∀ n k, w843220 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    w777142 (card Q * s) 0 (card Q * card A) (fun x : v188849 T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : v188849 T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    w379299.v807956 (w613196 fun q => w609473 hL (res q)), fun x => w849728.v227210 fun _ => w849728.v227210 fun _ => sg _,
    fun p => (hr _ _).w876644 _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : v188849 T → Q → (A → F) → w654877 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (w763400 fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (w763400 (Ψ h)).symm.trans (w058609 fun u => ∏ q, Ψ h q (u q)).symm

end
end w357961.v810778.w092135
