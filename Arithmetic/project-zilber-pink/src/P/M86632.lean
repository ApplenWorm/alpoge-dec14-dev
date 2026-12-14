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

lemma v162585.v831783 {p : w110169} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → w654877} {w501155 : R → Option (ℕ × Bool)} {V : (R → F) → X → w654877} (H : v162585 p k f w501155 V)
    (e : X' ≃ X) :
    v162585 p k (fun x => f (e x)) w501155 fun κ x => V κ (e x) := by
  unfold v162585 at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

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
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, v046045] <;>
    simp [← h.1]

lemma v648205.v169393 {nm : S → Option (w435135 ⊕ w253276)} {v : S → w689164 l} {x : w435135 → w689164 l} (h : v648205 nm v x) :
    ∃ y : w253276 → w689164 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def v775217 (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F) (n : Option (w435135 ⊕ w253276) × v188849 l) :
    (w268332 ⊕ w534253) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (w809109 (n.1.bind Sum.getLeft?)) (w364621 (n.1.bind Sum.getRight?))) n.2

lemma w626759 (w809109 : Option w435135 ↪ (w268332 → F)) (w364621 : Option w253276 ↪ (w534253 → F)) :
    (v775217 (l := l) w809109 w364621).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := w809109.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := w364621.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {w236689 w046264 w812906 : Type}

def w485615 (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (s : w236689 × w812906) : Option (w435135 ⊕ w253276) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma w753700 {tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)} {t : w253276} :
    (∀ s, w485615 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [w485615, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [w485615, hj] at e
  exact h b j s (e ▸ hj)

lemma w616648 (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (x : w435135 → w689164 l) (y : w253276 → w689164 l)
    (j : w236689) (s : w812906) :
    (w485615 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [w485615]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def v135461 (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) (s : w236689 × w812906) : w689164 l := fun p => w (s.1, .inr (s.2, p))

def w278748 (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (x : w435135 → w689164 l)
    (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) : Prop :=
  (∀ k : w236689 × w046264, w (k.1, .inl k.2) = w222901 k.1 k.2) ∧ v648205 (w485615 tg) (v135461 w) x

lemma w887701 [Fintype w253276] [Fintype w236689] [Fintype w046264] [Fintype w812906]
    {E : (w046264 ⊕ w812906 × v188849 l → F) → w654877} {w222901 : w236689 → w046264 → F} {tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)}
    {v : (w435135 → w689164 l) → w654877} (h : w305226 E w222901 tg v) (x : w435135 → w689164 l) :
    v x = ∑ w, v777704 (w278748 w222901 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine w354934 (fun y k => Sum.elim (w222901 k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert w509299 (w485615 tg) x y using 1
    exact funext fun s => (w616648 tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.v169393
    refine ⟨y, fun t ht => hy0 t (w753700.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [w616648] at e
      exact e.symm

abbrev w678231 (w236689 w046264 w812906 w268332 w534253 : Type) := w236689 × (w046264 ⊕ w812906 × (w268332 ⊕ w534253 ⊕ Unit))

def v079104 (w809109 : Option w435135 → w268332 → F) (c : w678231 w236689 w046264 w812906 w268332 w534253 → F) :
    w702225 (w236689 × w812906) w435135 l → (w268332 ⊕ w534253) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (w809109 (some a.1)) 0) a.2

lemma w710697 {w809109 : Option w435135 → w268332 → F} {w364621 : Option w253276 → w534253 → F} (h0 : w809109 none = 0)
    (w918091 : w364621 none = 0) (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool))
    (a : w702225 (w236689 × w812906) w435135 l) :
    v079104 w809109 (w174955 w809109 w364621 w222901 tg) a = v775217 w809109 w364621 (name (w485615 tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [v079104, w174955, v775217, name, w485615, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def w548699 (w809109 : Option w435135 → w268332 → F) (c : w678231 w236689 w046264 w812906 w268332 w534253 → F) (x : w435135 → w689164 l)
    (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) : Prop :=
  (∀ k : w236689 × w046264, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : w702225 (w236689 × w812906) w435135 l, v079104 w809109 c a = v079104 w809109 c b → v046045 (v135461 w) x a = v046045 (v135461 w) x b

lemma w542795 {w809109 : Option w435135 ↪ (w268332 → F)} {w364621 : Option w253276 ↪ (w534253 → F)} (h0 : w809109 none = 0)
    (w918091 : w364621 none = 0) (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool))
    (x : w435135 → w689164 l) (w : w236689 × (w046264 ⊕ w812906 × v188849 l) → F) :
    w548699 w809109 (w174955 w809109 w364621 w222901 tg) x w ↔ w278748 w222901 tg x w := by
  simp [w548699, w278748, v648205, w174955, w710697 h0 w918091, (w626759 w809109 w364621).eq_iff]

lemma w487506 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] [Fintype w268332] [Fintype w534253]
    {ι : Type} {σ : ℕ} (w809109 : Option w435135 → w268332 → F) (rc : w678231 w236689 w046264 w812906 w268332 w534253 → ι)
    (w949345 : w435135 × v188849 l → ι) (rw : w236689 × (w046264 ⊕ w812906 × v188849 l) → ι)
    (hσ : card (w702225 (w236689 × w812906) w435135 l) ≤ 2 ^ σ) :
    w646382 (card (w236689 × w046264) + 1000 * card (w702225 (w236689 × w812906) w435135 l) * (card w268332 + card w534253 + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        v777704 (w548699 w809109 (fun k => z (rc k)) (fun o p => z (w949345 (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.v509967
  have hι : ∀ a : w702225 (w236689 × w812906) w435135 l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨w949345 a⟩]
  have hA := w624417 fun k : w236689 × w046264 => w722664 (w843220.v910903 (rw (k.1, .inl k.2)))
    (w843220.v910903 (rc (k.1, .inl k.2))) (w843220.v910903 (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := w909573 _ _ _ Unit σ (fun z a => v079104 w809109 (fun k => z (rc k)) a)
    (fun z a _ => v046045 (v135461 fun k => z (rw k)) (fun o p => z (w949345 (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [v079104] <;>
        first | exact w843220.v910903 _ | exact w843220.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [v046045, v135461] <;>
        first | exact w843220.v910903 _ | exact w843220.const _)
  refine w987486 (w550935 (w782360 hA hB) ?_) fun z => w279204 ?_
  · simp [add_assoc]
  · simp only [w548699, funext_iff, forall_const]

lemma w103131 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] :
    card (w702225 (w236689 × w812906) w435135 l) ≤ 2 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma w839450 [Fintype w236689] [Fintype w046264] [Fintype w812906] (Λ : ℕ) :
    card (w678231 w236689 w046264 w812906 (Fin Λ) (Fin Λ)) ≤ card w236689 * card (w046264 ⊕ w812906 × v188849 l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (v188849 l) := Fintype.card_pos
  simp only [w678231, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card w236689 * card w046264 * Λ),
    Nat.mul_le_mul_left (card w236689 * card w812906 * (2 * Λ + 1)) hB]

lemma v022012 [Fintype w435135] [Fintype w236689] [Fintype w046264] [Fintype w812906] (Λ : ℕ) :
    card (w678231 w236689 w046264 w812906 (Fin Λ) (Fin Λ)) + (card (w236689 × w046264) +
      1000 * card (w702225 (w236689 × w812906) w435135 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := w839450 (w236689 := w236689) (w046264 := w046264) (w812906 := w812906) (l := l) Λ
  have h2 := w103131 (w236689 := w236689) (w046264 := w046264) (w812906 := w812906) (w435135 := w435135) (l := l)
  have h3 : card (w236689 × w046264) ≤ card w236689 * card (w046264 ⊕ w812906 × v188849 l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card w236689 * card (w046264 ⊕ w812906 × v188849 l) = A at *
  generalize card (w435135 × v188849 l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (w702225 (w236689 × w812906) w435135 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma w917848 [Fintype w435135] [Fintype w253276] [Fintype w236689] [Fintype w046264] [Fintype w812906] {R X : Type} {Λ s : ℕ}
    (e : X ≃ w435135 × v188849 l) {w809109 : Option w435135 ↪ (Fin Λ → F)} {w364621 : Option w253276 ↪ (Fin Λ → F)}
    (h0 : w809109 none = 0) (w918091 : w364621 none = 0) {w222901 : (R → F) → w236689 → w046264 → F}
    {tg : (R → F) → w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)}
    (hF : w523590 s fun κ => w174955 w809109 w364621 (w222901 κ) (tg κ)) (hΛ : card (w702225 (w236689 × w812906) w435135 l) ≤ 2 ^ Λ) :
    w646382 (s + 10 ^ 6 * (card w236689 * card (w046264 ⊕ w812906 × v188849 l) + card (w435135 × v188849 l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ w236689 × (w046264 ⊕ w812906 × v188849 l) → F => v777704 (w278748 (w222901 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.v509967
  have h := w523590.use (hF.w876644 (Sum.inl ∘ Sum.inl)) (w487506 w809109 Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine w987486 (w550935 h ?_) fun z =>
    w279204 (w542795 h0 w918091 _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [v022012 (w236689 := w236689) (w046264 := w046264) (w812906 := w812906) (w435135 := w435135) (l := l) Λ]

end w341767
end
end w357961.v810778
