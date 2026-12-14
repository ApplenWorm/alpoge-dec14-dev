module

public import P.M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w136327
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set v297605} {G : ℝ} {F : Flat} {ψ : w838692 R B G}

theorem w515297 (F : Flat) (y : A → v297605) : F.g y = w772680 (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [v412880.g, F.w995867 _ y isEmptyElim, zero_div, ← w661398,
      Subsingleton.elim y fun _ => 0, w848425]
  · rw [F.w385255, w661398]

theorem w852539 (ψ : w838692 R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.w922868 b pos' f

section
variable (hG : 0 < G) (h : ψ.w024565 F.tov412880 Subtype.val id)
include hG h

private theorem w644302 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (w772680 (Subtype.val '' insert q (Set.range pos)) - w772680 (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.w053943 hG (F := F.tov412880.v663963 Subtype.val) (fun T y => h T y) b pos q
  simp only [v412880.w155191, w515297, Set.range_comp, e] at h1
  linarith [w852539 ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem w892666 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (w772680 (Subtype.val '' (Set.range pos' ∪ Z)) - w772680 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using w852539 ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := w644302 hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem w533496 [Nonempty A'] (b : B) {K : Set v297605} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : v297605) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : v297605) ∈ K) :
    ψ.I b pos ≤ w772680 K + (ψ.I b pos' - w772680 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : w772680 (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ w772680 K :=
    w217900 (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [w892666 hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem w824565 (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : v297605) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.w573331 hG (F := F.tov412880.v663963 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.w749239] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : v297605) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end w357961.v174784.w136327
