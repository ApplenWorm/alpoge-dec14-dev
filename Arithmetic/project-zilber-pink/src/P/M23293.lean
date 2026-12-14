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
variable {D i u m m' : ℕ} {p : w049791} {X A w559729 : Type} [Fintype A] [Fintype w559729] {f : X → w654877}
  {f' : X → A → w654877} {n : X → A → Bool → ℕ}
lemma w742343 (h : ∀ x, v860484 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    v860484 D i p u m f f' n :=
  fun x => h x ()
lemma w962895 (h : v860484 D i p u m f f' n) (x : X) :
    v860484 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma v847551 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : v860484 D i p u m f f' n :=
  ((v860484.const (f := fun _ : X => (0 : w654877)) (m := 0) (fun _ => w988864.v665726) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma v450570 (h : v860484 D i p u m f f' n) (M : X → w654877) (he : ∀ x, w988864 0 i (M x))
    (hn : ∀ x, w225675 D (M x) ≤ 2 ^ m') :
    v860484 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.v586620 (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma w663743 (h : v860484 D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    v860484 D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma w326425 {f' : X → (A → F) → w654877} {g : X → (A → F) → Bool × w559729 → F}
    (h : v860484 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    v860484 D i p u m f (fun x (a : A ⊕ Bool × w559729 → F) =>
      v777704 ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [w995779]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma w250929 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → w654877) (f : J → V → w654877) :
    ∑ u : J → V, G (fun j => u j) * (v777704 (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [w689352, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [w147641 fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma w268307 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma w377246 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [w268307, Fintype.sum_sum_type]
lemma w254539 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [w268307, Fintype.sum_prod_type]
lemma w950762 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [w268307]
  exact sum_comm
lemma w502403 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma w569586 (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (w451517 : J → K)
def v908000 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => v777704 (κ = w451517 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma w343731 {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, w451517 (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (w451517 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    w682678 (v908000 e w451517 y) = ∏ κ, w682678 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine w652516 (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨w451517 j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [v908000, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact w831236.1 (q.symm.trans (w147641 trivial))
  · simp only [v908000, Sum.elim_inl, Sum.elim_inr]
    rw [w286000]
    simp [Sum.forall, hk]
lemma w645708 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, w843220 (y · p)) (p) :
    w843220 fun z => v908000 e w451517 (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [v908000, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [w843220.const _, h (j, .inl (.inr t))]
    · simp only [v908000, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact w843220.const _
  · exact h (j, .inr v)
end

lemma w964351 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    w682678 (v908000 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, w682678 fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, w682678 fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (w343731 e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end w357961.v810778.w787142
