module

public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361.w162142
open Finset w933934 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable {𝓦 : w614186} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E] [Fintype H] [Fintype G]

lemma w622566 (t : Prop) (l : Λ) : 𝓦.w588642 Λ fun a => v777704 (t → a l = 0) := by
  by_cases ht : t
  · simpa [ht] using 𝓦.w876644 (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.w220534 1 (.inr rfl)

lemma w208315 (en : P → Bool → V) (T : S → Prop) (v : S → V) (l : S → Λ) :
    w765278 (card S) en (fun _ => 0) fun x : V → Λ → 𝓦.W => v777704 (∀ s, T s → x (v s) (l s) = 0) :=
  ((w765278.v227210 (N := fun _ => 1) (n := fun _ _ => 0) fun s => w765278.v807956 (v s) (w622566 (T s) (l s))).mono
    (by simp) (by simp)).congr fun x => (w781523 _).symm

lemma w649264 [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    w696482 𝓦 ((4 * i + 3) * card E) (w372381 fun o => Equiv.addRight (g o))
      (fun p => ∑ s : Fin i, o097893 fun e => pos s e = p.1 ∧ mv s e = some p.2) (pos 0) (pos i) := by
  induction i with
  | zero => exact (w696482.v859438 (fun _ => none) fun _ => rfl).mono (by simp) (by simp)
  | succ i ih =>
    have edge := w696482.v859438 (𝓦 := 𝓦) (en := w372381 fun o => Equiv.addRight (g o)) (a := pos i) (b := pos (i + 1))
      (fun e => (mv i e).map fun o => (pos i e, o)) fun e => by
        rw [step]
        cases mv i e
        exacts [(add_zero _).symm, ⟨false, true, rfl, rfl⟩]
    refine (ih.trans edge).mono (le_of_eq (by ring)) ?_
    rintro ⟨u, o⟩
    rw [Fin.sum_univ_castSucc]
    refine add_le_add le_rfl (w623061 fun e he => ?_)
    obtain ⟨o', ho, e'⟩ := Option.map_eq_some_iff.1 he
    cases e'
    exact ⟨rfl, ho⟩

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

lemma w385544 {W : Type} [Fintype W] [Zero W] {p c : E → H} {s : E → (Q × H) × B}
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e) (w : E → W) (T : (E → W) → Prop) :
    ∑ y : H → (Q × H) × Bool × B → W,
      v777704 (∀ e, w e = y (p e) ((s e).1, true, (s e).2)) * v777704 (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        v777704 (∀ z : H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) → y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q : Q × H, v777704 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) = (v777704 (T w) : w654877) := by
  simp only [w781523, w123454]
  let start : H × (Q × H) × B → W := Function.extend (fun e => (p e, s e)) w fun _ => 0
  have used : ∀ e, start (p e, s e) = w e := inj.extend_apply w _
  have unused : ∀ z, (¬ ∃ e, (p e, s e) = z) → start z = 0 := Function.extend_apply' w _
  refine w828571 ?_ fun hT => ?_
  · rintro y ⟨⟨⟨put, test⟩, -⟩, carry⟩
    convert test using 1
    exact funext fun e => by rw [put, carry, hc]
  refine ⟨fun v u => start (cond u.2.1 v (v - u.1.2), u.1, u.2.2),
    ⟨⟨⟨fun e => (used e).symm, ?_⟩, unused⟩, ?_⟩, ?_⟩
  · convert hT using 1
    exact funext fun e => by simp only [cond, ← hc, add_sub_cancel_right, used]
  · intro q v t
    simp only [cond, add_sub_cancel_right]
  · rintro y ⟨⟨⟨put, -⟩, zero⟩, carry⟩
    have first : ∀ z : H × (Q × H) × B, y z.1 (z.2.1, true, z.2.2) = start z := fun z => by
      by_cases hz : ∃ e, (p e, s e) = z
      · obtain ⟨e, rfl⟩ := hz
        rw [used, put]
      · rw [unused z hz, zero z hz]
    funext v ⟨q, b, t⟩
    cases b
    · exact ((congrArg (y · (q, false, t)) (sub_add_cancel v q.2)).symm.trans (carry q _ t).symm).trans
        (first (v - q.2, q, t))
    · exact first (v, q, t)

lemma w136267 {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : w696482 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1) (cl w995636 : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → w654877,
      w765278 (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, v777704 (∀ j, x (a j) (cl j) = x (b j) (w995636 j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Q × H, v777704 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) := by
  let cell : Bool → (Q × H) × B → Λ ⊕ (Q × H) × Bool × B := fun o u => .inr (u.1, o, u.2)
  have w812748 := hw _ (fun e => .inl (cond e.2 cl w995636 e.1)) fun e => cell true (s e)
  have meet := w696482.v859438 (𝓦 := 𝓦) (en := en) (a := c) (b := c) (fun _ => none) (fun _ => rfl) _
    (fun j => cell false (s (j, true))) fun j => cell false (s (j, false))
  have zero := w208315 (𝓦 := 𝓦) en (fun z : H × (Q × H) × B => ¬ ∃ e, (p e, s e) = z) Prod.fst
    fun z => cell true z.2
  refine ⟨_, ((w812748.mul meet).mul zero).mono (le_of_eq ?_) (by simp), fun x => ?_⟩
  · simp only [Fintype.card_prod]
    ring
  · exact (w385544 inj hc (fun e => x (cond e.2 a b e.1) (cond e.2 cl w995636 e.1))
      fun w => ∀ j, w (j, true) = w (j, false)).symm

end
end w357961.v810778.v900361.w162142
