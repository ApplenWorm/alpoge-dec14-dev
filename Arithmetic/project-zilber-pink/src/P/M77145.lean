module
public import P.M45971
public import P.M06101

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w357961.w080701 w357961.w080701.w063112

namespace w133950

theorem w244946 {D Γ : Type} [DecidableEq D] {V : w131897 → Γ} (hV : Loc V) (J : Finset v642603)
    (s : Finset D) : ∃ (h : D → w328301) (I : D → Finset v642603), (∀ j ∈ s, DependsOn (w205776 (h j) V) (I j : Set v642603)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := w413485 hV (J ∪ s.biUnion I)
    have w513829 : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have w713276 : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (w713276 j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact w513829
      · simp only [Function.update_of_ne (w713276 j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with w110581 | hjs
        · exact absurd w110581.symm hij
        · simp only [Function.update_self, Function.update_of_ne (w713276 j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with w110581 | hjs
        · subst w110581
          simp only [Function.update_self, Function.update_of_ne (w713276 i his)]
          exact hs i his
        · simp only [Function.update_of_ne (w713276 i his), Function.update_of_ne (w713276 j hjs)]
          exact h3 i his j hjs hij

theorem w678413 {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, w131897 → Γ j} {I : D → Finset v642603}
    (h : ∀ j, DependsOn (Y j) (I j : Set v642603)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset v642603) : Set v642603) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem w098636 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) (g : w328301) :
    w380137 fun α => w205776 g (Z α) := by
  refine ⟨fun α => (h.1 α).w205776 g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.v361912 h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, w205776 g (Z α) ω = c α) = w205776 g (fun ω => ∀ α, Z α ω = c α) from rfl, w428642 g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => w205776 g (Z α) ω = c α) = w205776 g (fun ω => Z α ω = c α) from rfl, w428642 g hl']

end w133950

theorem w241625 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, w131897 → Γ α} {B : ∀ α, w131897 → Δ α}
    (h : w380137 fun α => v908891 (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (v908891 (A α) (B α))) := fun α => (h.1 α).v328050.fintype
  let T : ∀ α, w131897 → Set.range (v908891 (A α) (B α)) := fun α ω => ⟨v908891 (A α) (B α) ω, ω, rfl⟩
  have hT : w380137 T := by
    refine ⟨fun α => (h.1 α).w966344 fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : v780494 (fun ω => ∀ α, T α ω = c α) = v780494 (fun ω => ∀ α, v908891 (A α) (B α) ω = (c α).1) :=
      w262259 fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => w262259 fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact w883580.w645911 hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem w198759 {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → w131897 → Γ}
    (hL : w369767 fun ω j => L j ω) {Z : w131897 → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : w131897 → Γ} (hℓ : w369767 ℓ)
    {W : w131897 → Δ} (hW : Loc W) :
    ∃ g : D → w328301, (∀ j, w205776 (g j) ℓ = L j) ∧ w380137 (fun j => v908891 (L j) (w205776 (g j) W)) ∧
      Indep (fun ω j => (L j ω, w205776 (g j) W ω)) Z := by
  obtain ⟨w847787, w632629⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := w133950.w244946 (hℓ.1.v908891 hW) w847787 (Finset.univ : Finset D)
  let C : D → w131897 → Γ × Δ := fun j => w205776 (h j) (v908891 ℓ W)
  have w839042 : ∀ j, DependsOn (C j) (I j : Set v642603) := fun j => h1 j (Finset.mem_univ _)
  have w683248 : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) w847787 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have w462333 : ∀ j, DependsOn (w205776 (h j) ℓ) (I j : Set v642603) := fun j =>
    w366782 (w839042 j) fun ω ω' e => congrArg Prod.fst e
  have w000959 : w369767 fun ω j => w205776 (h j) ℓ ω :=
    w834876.2 ⟨fun j => hℓ.w205776 (h j), w902886 w462333 w683248⟩
  have w658307 : Indep (fun ω j => w205776 (h j) ℓ ω) Z := w188743 (w133950.w678413 w462333) w632629 hdis
  obtain ⟨k, w578897, w053627⟩ := w058781 (w658307.1.v908891 w658307.2.1) (hi.1.v908891 hi.2.1)
    (w083852 w658307 hi (w664926 w000959 hL) fun _ => rfl)
  have c1 : ∀ j, w205776 (k * h j) ℓ = L j := by
    intro j
    rw [w514767]
    funext ω
    exact congrFun (congrFun w578897 ω) j
  have c2 : ∀ j, v908891 (L j) (w205776 (k * h j) W) = w205776 k (C j) := by
    intro j
    rw [← c1 j, w514767, w514767]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => v908891 (L j) (w205776 (k * h j) W)) = fun j => w205776 k (C j) from funext c2]
    exact w133950.w098636 (w902886 w839042 w683248) k
  · have e : (fun ω j => (L j ω, w205776 (k * h j) W ω)) = w205776 k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have w858106 : Indep (fun ω j => C j ω) Z := w188743 (w133950.w678413 w839042) w632629 hdis
    have := w858106.w205776 k
    rw [w053627] at this
    rw [e]
    exact this

end w883580.Field
