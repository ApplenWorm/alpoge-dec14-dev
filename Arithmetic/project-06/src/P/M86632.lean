module

public import P.M75134

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma v162585.v831783 {p : w110169} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → w654877}
    {w501155 : R → Option (ℕ × Bool)} {V : (R → F) → X → w654877} (H : v162585 p k f w501155 V) (e : X' ≃ X) :
    v162585 p k (fun x => f (e x)) w501155 fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => w225675 p.w196953.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace w341767
variable {w435135 w253276 S w268332 w534253 : Type} {l : ℕ}

abbrev w702225 (S w435135 : Type) (l : ℕ) := Bool × S × v188849 l ⊕ w435135 × v188849 l

def name (nm : S → Option (w435135 ⊕ w253276)) : w702225 S w435135 l → Option (w435135 ⊕ w253276) × v188849 l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def v046045 (v : S → w689164 l) (x : w435135 → w689164 l) : w702225 S w435135 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def v648205 (nm : S → Option (w435135 ⊕ w253276)) (v : S → w689164 l) (x : w435135 → w689164 l) : Prop :=
  ∀ a b : w702225 S w435135 l, name nm a = name nm b → v046045 v x a = v046045 v x b

lemma w509299 (nm : S → Option (w435135 ⊕ w253276)) (x : w435135 → w689164 l) (y : w253276 → w689164 l) :
    v648205 nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : w702225 S w435135 l, v046045 (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma v648205.v169393 {nm : S → Option (w435135 ⊕ w253276)} {v : S → w689164 l} {x : w435135 → w689164 l} (h : v648205 nm v x) :
    ∃ y : w253276 → w689164 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def v775217 (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F) (n : Option (w435135 ⊕ w253276) × v188849 l) :
    (w268332 ⊕ w534253) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (w809109 (n.1.bind Sum.getLeft?)) (w364621 (n.1.bind Sum.getRight?))) n.2

lemma w626759 (w809109 : Option w435135 ↪ (w268332 → F)) (w364621 : Option w253276 ↪ (w534253 → F)) :
    (v775217 (l := l) w809109 w364621).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := w809109.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := w364621.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {w236689 w046264 w812906 : Type}

def w485615 (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (s : w236689 × w812906) : Option (w435135 ⊕ w253276) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma w753700 {tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)} {t : w253276} :
    (∀ s, w485615 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [w485615, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [w485615, hs] at e
  exact h b j s (e ▸ hs)

lemma w616648 (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (x : w435135 → w689164 l) (y : w253276 → w689164 l) (j : w236689) (s : w812906) :
    (w485615 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold w485615
  rcases tg j s with _ | _ | _ <;> rfl

def v135461 (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) (s : w236689 × w812906) : w689164 l := fun p => w (s.1, .inr (s.2, p))

def w278748 (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (x : w435135 → w689164 l)
    (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) : Prop :=
  (∀ k : w236689 × w046264, w (k.1, .inl k.2) = w222901 k.1 k.2) ∧ v648205 (w485615 tg) (v135461 w) x

lemma w887701 [Fintype w253276] [Fintype w236689] [Fintype w046264] [Fintype w812906] {E : (w046264 ⊕ w812906 × v188849 l → F) → w654877}
    {w222901 : w236689 → w046264 → F} {tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)} {v : (w435135 → w689164 l) → w654877} (h : w305226 E w222901 tg v)
    (x : w435135 → w689164 l) : v x = ∑ w, v777704 (w278748 w222901 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← w753700, ← w616648]
  refine w354934 (fun y k => Sum.elim (w222901 k.1) (fun p => (w485615 tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, w509299 _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, w485615 tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, w573381⟩ := hw.2.v169393
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (w573381 (j, s)) p).symm]

abbrev w678231 (w236689 w046264 w812906 w268332 w534253 : Type) := w236689 × (w046264 ⊕ w812906 × (w268332 ⊕ w534253 ⊕ Unit))

def v079104 (w809109 : Option w435135 → w268332 → F) (c : w678231 w236689 w046264 w812906 w268332 w534253 → F) : w702225 (w236689 × w812906) w435135 l → (w268332 ⊕ w534253) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (w809109 (some a.1)) 0) a.2

lemma w710697 {w809109 : Option w435135 → w268332 → F} {w364621 : Option w253276 → w534253 → F} (h0 : w809109 none = 0) (w918091 : w364621 none = 0)
    (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (a : w702225 (w236689 × w812906) w435135 l) :
    v079104 w809109 (w174955 w809109 w364621 w222901 tg) a = v775217 w809109 w364621 (name (w485615 tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [v079104, v775217, name, w485615, w174955, h0, w918091]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def w548699 (w809109 : Option w435135 → w268332 → F) (c : w678231 w236689 w046264 w812906 w268332 w534253 → F) (x : w435135 → w689164 l)
    (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) : Prop :=
  (∀ k : w236689 × w046264, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : w702225 (w236689 × w812906) w435135 l, v079104 w809109 c a = v079104 w809109 c b → v046045 (v135461 w) x a = v046045 (v135461 w) x b

lemma w542795 {w809109 : Option w435135 ↪ (w268332 → F)} {w364621 : Option w253276 ↪ (w534253 → F)} (h0 : w809109 none = 0) (w918091 : w364621 none = 0)
    (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (x : w435135 → w689164 l)
    (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) : w548699 w809109 (w174955 w809109 w364621 w222901 tg) x w ↔ w278748 w222901 tg x w := by
  simp only [w548699, w710697 h0 w918091, (w626759 w809109 w364621).eq_iff]
  rfl

lemma w487506 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] [Fintype w268332] [Fintype w534253] {ι : Type} {σ : ℕ}
    (w809109 : Option w435135 → w268332 → F) (rc : w678231 w236689 w046264 w812906 w268332 w534253 → ι) (w949345 : w435135 × v188849 l → ι)
    (rw : w236689 × (w046264 ⊕ w812906 × v188849 l) → ι) (hσ : card (w702225 (w236689 × w812906) w435135 l) ≤ 2 ^ σ) :
    w646382 (card (w236689 × w046264) + 1000 * card (w702225 (w236689 × w812906) w435135 l) * (card w268332 + card w534253 + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => v777704 (w548699 w809109 (fun k => z (rc k)) (fun o p => z (w949345 (o, p))) fun k => z (rw k)) := by
  let := Val.v509967
  have cons := w909573 ι (w702225 (w236689 × w812906) w435135 l) ((w268332 ⊕ w534253) ⊕ Fin l) Unit σ (fun z => v079104 w809109 fun k => z (rc k))
    (fun z a _ => v046045 (v135461 fun k => z (rw k)) (fun o p => z (w949345 (o, p))) a) hσ ?_ ?_
  · refine w987486 (w550935 (w782360 (w624417 fun k : w236689 × w046264 => w722664 (w843220.v910903 (rw (k.1, .inl k.2)))
      (w843220.v910903 (rc (k.1, .inl k.2))) (w843220.v910903 (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => w279204 ?_
    simp only [w548699, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [w843220.const _, w843220.const _, w843220.v910903 _, w843220.const _]
    · have : Nonempty ι := ⟨w949345 (o, p)⟩
      exact w843220.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [w843220.const _, w843220.v910903 _]
    · exact w843220.v910903 _

lemma w103131 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] :
    card (w702225 (w236689 × w812906) w435135 l) ≤ 2 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma w839450 [Fintype w236689] [Fintype w046264] [Fintype w812906] (Λ : ℕ) :
    card (w678231 w236689 w046264 w812906 (Fin Λ) (Fin Λ)) ≤ card w236689 * card (w046264 ⊕ w812906 × v188849 l) * (2 * Λ + 1) := by
  have hS : card w812906 ≤ card w812906 * card (v188849 l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma v022012 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] (Λ : ℕ) :
    card (w678231 w236689 w046264 w812906 (Fin Λ) (Fin Λ)) + (card (w236689 × w046264) +
      1000 * card (w702225 (w236689 × w812906) w435135 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have w078760 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (w678231 w236689 w046264 w812906 (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (w839450 (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (w236689 × w046264) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (w702225 (w236689 × w812906) w435135 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := w103131 (w435135 := w435135) (w236689 := w236689) (w046264 := w046264) (w812906 := w812906) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma w917848 [Fintype w435135] [Fintype w253276] [Fintype w236689] [Fintype w046264] [Fintype w812906] {R X : Type} {Λ s : ℕ}
    (e : X ≃ w435135 × v188849 l) {w809109 : Option w435135 ↪ (Fin Λ → F)} {w364621 : Option w253276 ↪ (Fin Λ → F)} (h0 : w809109 none = 0)
    (w918091 : w364621 none = 0) {w222901 : (R → F) → w236689 → w046264 → F} {tg : (R → F) → w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)}
    (hF : w523590 s fun κ => w174955 w809109 w364621 (w222901 κ) (tg κ)) (hΛ : card (w702225 (w236689 × w812906) w435135 l) ≤ 2 ^ Λ) :
    w646382 (s + 10 ^ 6 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ w236689 × (w046264 ⊕ w812906 × v188849 l) → F => v777704 (w278748 (w222901 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.v509967
  have key := w523590.use (hF.w876644 (R := (R ⊕ X) ⊕ w236689 × (w046264 ⊕ w812906 × v188849 l)) fun r => .inl (.inl r))
    (w487506 w809109 .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine w987486 (w550935 key ?_) fun z => w279204 (w542795 h0 w918091 ..).symm
  have := v022012 (w435135 := w435135) (w236689 := w236689) (w046264 := w046264) (w812906 := w812906) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end w341767
end
end w357961.v810778
