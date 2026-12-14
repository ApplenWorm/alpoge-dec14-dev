module

public import P.M76094

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

def w381882 {l : ℕ} (L : Finset (Fin l)) (s : v188849 l) : v188849 l := ∑ i ∈ L, Pi.single i (s i)

lemma w869943 {l : ℕ} (s : v188849 l) : w381882 univ s = s := univ_sum_single s

lemma w533135 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → v188849 l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → v188849 l} {u : (ι → F) → v188849 l × Q → F} {v : (ι → F) → K → F},
      (∀ i, w843220 (s · i)) → (∀ p, w843220 (u · p)) → (∀ k, w843220 (v · k)) →
      w516496 (129 * #L * card (v188849 l × Q) + card K) fun x =>
        v777704 (∀ k, v x k = u x ((r k).1 + w381882 L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu w573381
    refine (w624417 fun k => w722664 (w573381 k) (hu (r k)) (w573381 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [w381882]
  | insert i L hi ih =>
    intro ι s u v hs hu w573381
    have w721853 : w516496 (card (v188849 l × Q) * 128) fun x : ι ⊕ v188849 l × Q → F => v777704 (∀ p : v188849 l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine w987486 (w624417 fun p : v188849 l × Q => w817915 (.v910903 (.inr p)) ((hs i).w876644 .inl) ((hu p).w876644 .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).w876644 .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases w506225 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have w433116 := ih (ι := ι ⊕ v188849 l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).w876644 .inl) (fun _ => .v910903 _)
      fun k => (w573381 k).w876644 .inl
    refine w550935 (w243959 (w782360 w721853 w433116) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, w381882, sum_insert hi, add_comm (Pi.single i (s x i) : v188849 l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma w793540 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → v188849 l × Q) {s : (ι → F) → v188849 l}
    {u : (ι → F) → v188849 l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, w843220 (s · i)) (hu : ∀ p, w843220 (u · p))
    (w573381 : ∀ k, w843220 (v · k)) :
    w516496 (129 * l * card (v188849 l × Q) + card K) fun x => v777704 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [w869943, card_univ, Fintype.card_fin] using w533135 r univ hs hu w573381

lemma w806685 {l T : ℕ} (τ : v188849 l → v188849 T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → v188849 l × Q) :
    w851932 (card (v188849 l × Q) + ((129 * l * card (v188849 l × Q) + card (v188849 l × Q)) +
      (129 * l * card (v188849 l × Q) + card K))) fun z : v188849 T → Fin l ⊕ v188849 l × Q ⊕ K → F =>
      v777704 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have w140948 := w793540 (ι := v188849 T × ((Fin l ⊕ v188849 l × Q ⊕ K) ⊕ v188849 l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .v910903 _) (fun _ => .v910903 _) fun _ => .v910903 _
  have w588948 := w793540 (ι := v188849 T × ((Fin l ⊕ v188849 l × Q ⊕ K) ⊕ v188849 l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .v910903 _) (fun _ => .v910903 _) fun _ => .v910903 _
  refine w322627 (w256543 (w599661 (w782360 w140948 w588948))) le_rfl fun z => ?_
  simp only [w781523, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (v810778.w285766.w963056 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem w683190 {T' l T : ℕ} (ε : v188849 T' × v188849 l ≃+ v188849 T) (Q : Type) [Fintype Q] (S : v188849 l → Prop) :
    w152878 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : v188849 T → v188849 l × Q ⊕ Q × {j // S j} → F =>
      v777704 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (v188849 l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    w322627 (w806685 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => w279204 ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (v188849 l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (v188849 l × Q))]
  have two : ∀ a b : v188849 l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have w352388 : ∀ a b : v188849 l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, w352388, Subtype.forall]

end
end w357961.v810778
