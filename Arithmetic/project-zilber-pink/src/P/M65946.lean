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

private lemma w695412 {ι B : Type} {f : (ι → F) → F} (h : w843220 f) : w843220 fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma w605358 {ι : Type} (i : ι) : w843220 fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma w533135 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → v188849 l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → v188849 l} {u : (ι → F) → v188849 l × Q → F} {v : (ι → F) → K → F},
      (∀ i, w843220 (s · i)) → (∀ p, w843220 (u · p)) → (∀ k, w843220 (v · k)) →
      w516496 (129 * #L * card (v188849 l × Q) + card K) fun x =>
        v777704 (∀ k, v x k = u x ((r k).1 + w381882 L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu w573381
    refine (w624417 fun k => w722664 (w573381 k) (hu (r k)) (w573381 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [w381882]
  | @insert i L hi ih =>
    intro ι s u v hs hu w573381
    have w939384 : w516496 (card (v188849 l × Q) * 128) fun y : ι ⊕ (v188849 l × Q) → F =>
        v777704 (∀ p : v188849 l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      w624417 fun p => w817915 (w605358 (Sum.inr p : ι ⊕ (v188849 l × Q))) (w695412 (hs i)) (w695412 (hu p)) (w695412 (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := w782360 w939384 (ih (ι := ι ⊕ (v188849 l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => w695412 (hs j))
      (fun p => w605358 (Sum.inr p : ι ⊕ (v188849 l × Q))) (fun k => w695412 (w573381 k)))
    refine w550935 (w243959 (q := fun x => ∀ k, v x k = u x ((r k).1 + w381882 (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : w381882 (insert i L) (s x) = w381882 L (s x) + Pi.single i (s x i) := by
        rw [w381882, w381882, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases w506225 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases w506225 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma w793540 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → v188849 l × Q) {s : (ι → F) → v188849 l}
    {u : (ι → F) → v188849 l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, w843220 (s · i)) (hu : ∀ p, w843220 (u · p))
    (w573381 : ∀ k, w843220 (v · k)) :
    w516496 (129 * l * card (v188849 l × Q) + card K) fun x => v777704 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [w381882, Finset.univ_sum_single] using w533135 r Finset.univ hs hu w573381

lemma w806685 {l T : ℕ} (τ : v188849 l → v188849 T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → v188849 l × Q) :
    w851932 (card (v188849 l × Q) + ((129 * l * card (v188849 l × Q) + card (v188849 l × Q)) +
      (129 * l * card (v188849 l × Q) + card K))) fun z : v188849 T → Fin l ⊕ v188849 l × Q ⊕ K → F =>
      v777704 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := w793540 (ι := v188849 T × ((Fin l ⊕ v188849 l × Q ⊕ K) ⊕ v188849 l × Q)) (K := v188849 l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => w605358 _) (fun _ => w605358 _) (fun _ => w605358 _)
  have h2 := w793540 (ι := v188849 T × ((Fin l ⊕ v188849 l × Q ⊕ K) ⊕ v188849 l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => w605358 _) (fun _ => w605358 _) (fun _ => w605358 _)
  refine w322627 (w256543 (B := v188849 l × Q) (w599661 (T := T) (w782360 h1 h2))) le_rfl fun z => ?_
  simp only [← w807731]
  symm
  refine w285766.w963056 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem w683190 {T' l T : ℕ} (ε : v188849 T' × v188849 l ≃+ v188849 T) (Q : Type) [Fintype Q] (S : v188849 l → Prop) :
    w152878 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : v188849 T → v188849 l × Q ⊕ Q × {j // S j} → F =>
      v777704 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : v188849 l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : v188849 l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := w806685 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, w322627 h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (v188849 l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show v777704 _ = v777704 _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end w357961.v810778
