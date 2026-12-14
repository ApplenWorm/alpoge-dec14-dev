module

public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, w131897 → Λ α}

open Classical in
theorem w999363 (hT : w380137 T) {Δ : σ → Type} {A : ∀ α, w131897 → Δ α}
    (hA : ∀ α, w704569 (A α) (T α)) : w380137 A := by
  refine ⟨fun α => (hT.1 α).w966344 (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.v361912 hT.1
  have e1 : v780494 (fun ω => ∀ α, A α ω = c α) = v780494 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine w262259 fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : v780494 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, v780494 (fun ω => T α ω = v α) := by
    rw [w744597 hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact w262259 fun ω => funext_iff
  have w694113 : ∀ α, v780494 (fun ω => A α ω = c α) = ∑ u ∈ S α, v780494 (fun ω => T α ω = u) := by
    intro α
    rw [w262259 fun ω => hS α ω]
    rw [w744597 (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => w694113 α, Finset.prod_univ_sum]

theorem w645911 (hT : w380137 T) {Δ Δ' : σ → Type} {A : ∀ α, w131897 → Δ α} {B : ∀ α, w131897 → Δ' α}
    (hA : ∀ α, w704569 (A α) (T α)) (hB : ∀ α, w704569 (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, w704569 (v908891 (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := w999363 hT hA
  have w571457 := w999363 hT hB
  have w370917 := w999363 hT hAB
  refine ⟨Loc.v361912 iA.1, Loc.v361912 w571457.1, fun a b => ?_⟩
  have e1 : v780494 (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      v780494 (fun ω => ∀ α, v908891 (A α) (B α) ω = (a α, b α)) := by
    refine w262259 fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, v908891]
    exact forall_and.symm
  have e2 : v780494 (fun ω => (fun α => A α ω) = a) = v780494 (fun ω => ∀ α, A α ω = a α) :=
    w262259 fun ω => funext_iff
  have w694113 : v780494 (fun ω => (fun α => B α ω) = b) = v780494 (fun ω => ∀ α, B α ω = b α) :=
    w262259 fun ω => funext_iff
  rw [e1, e2, w694113, w370917.2, iA.2, w571457.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine w262259 fun ω => ?_
  simp only [v908891, Prod.mk.injEq]

theorem w955079 {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : w131897 → Λ₀}
    (hM : w369767 M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := w523873 hM e
  have h' : w369767 (v908891 (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [v908891] using h
  exact (w250976.1 h').2.2

theorem w873154 {Γ₀ w965044 : Type} (c : Γ₀) {B : w131897 → w965044} (hB : Loc B) : Indep (fun _ : w131897 => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [w147101 (A := fun _ : w131897 => c = c) fun _ => rfl, one_mul]
    exact w262259 fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [w030168 (A := fun _ : w131897 => c = a) fun _ => h, zero_mul]
    exact w030168 fun ω h' => h h'.1

theorem w935828 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, w131897 → Γ j} {Z' : ∀ j, w131897 → Δ j}
    (hP : w380137 fun j => v908891 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    w380137 (fun x : ι ⊕ ι => Sum.rec (motive := fun x => w131897 → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : v780494 (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => w131897 → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        v780494 (fun ω => ∀ j, v908891 (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine w262259 fun ω => ?_
      simp only [Sum.forall, v908891]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (w262259 fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end w883580
