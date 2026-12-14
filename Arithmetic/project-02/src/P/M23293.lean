module

public import P.M49497

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : w049791} {X A w559729 : Type} [Fintype A] [Fintype w559729] {f : X → w654877} {f' : X → A → w654877}
  {n : X → A → Bool → ℕ}
lemma w742343 (h : ∀ x, v860484 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : v860484 D i p u m f f' n :=
  fun x => h x ()
lemma w962895 (h : v860484 D i p u m f f' n) (x : X) :
    v860484 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma v847551 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : v860484 D i p u m f f' n :=
  ((v860484.const (f := fun _ : X => 0) (m := m) (fun _ => w988864.v665726) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma v450570 (h : v860484 D i p u m f f' n) (M : X → w654877) (he : ∀ x, w988864 0 i (M x)) (hn : ∀ x, w225675 D (M x) ≤ 2 ^ m') :
    v860484 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.v586620 (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma w663743 (h : v860484 D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    v860484 D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma w326425 {f' : X → (A → F) → w654877} {g : X → (A → F) → Bool × w559729 → F}
    (h : v860484 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    v860484 D i p u m f (fun x (a : A ⊕ Bool × w559729 → F) =>
      v777704 ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [w995779]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (v777704 (_ = g x _))]
  exact w967944 (g x a) fun b => v777704 ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma w250929 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → w654877) (f : J → V → w654877) :
    ∑ u : J → V, G (fun j => u j) * (v777704 (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (w689352 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, w279204 (iff_true_intro (by grind)), w841908, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma w268307 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma w377246 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [w268307, Fintype.sum_sum_type]
lemma w254539 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [w268307, Fintype.sum_prod_type]
lemma w950762 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [w268307]; exact sum_comm
lemma w502403 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma w569586 (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (w451517 : J → K)
def v908000 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => v777704 (κ = w451517 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma w343731 {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, w451517 (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (w451517 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    w682678 (v908000 e w451517 y) = ∏ κ, w682678 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, v908000 e w451517 y (i, .inl (.inr k)) = v908000 e w451517 y (j, .inl (.inr k))) ↔
      (∀ κ, (v777704 (κ = w451517 i) : F) = v777704 (κ = w451517 j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (w286000 e (Sum.elim (fun κ => v777704 (κ = w451517 i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => v777704 (κ = w451517 j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine w652516 _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, w841908] at this
    exact w831236.1 this.symm
  · simp [tg, hk]
lemma w645708 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, w843220 (y · p)) (p) :
    w843220 fun z => v908000 e w451517 (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [v908000, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine w843220.v740925 (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [w843220.const (ι := ι) (v777704 (a = w451517 j)), h _]
  · exact h _
end

lemma w964351 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : w682678 (v908000 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, w682678 fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, w682678 fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [w343731 e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end w357961.v810778.w787142
