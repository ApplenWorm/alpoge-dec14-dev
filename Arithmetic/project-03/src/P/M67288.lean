module

public import P.M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w136327
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set v297605} {G : ℝ} {F : Flat} {ψ : w838692 R B G}

theorem w515297 (F : Flat) (y : A → v297605) : F.g y = w772680 (Set.range y) := by
  rw [← w661398]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [v412880.g, F.w995867 _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, w848425]
  · exact F.w385255 y

theorem w852539 (ψ : w838692 R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.w922868 b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.w024565 F.tov412880 Subtype.val id)
include hG h

private theorem w644302 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (w772680 (Subtype.val '' insert q (Set.range pos)) - w772680 (Subtype.val '' Set.range pos)) := by
  have ht := ψ.w053943 hG (F := F.tov412880.v663963 Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [v412880.w155191, v412880.w155191, w515297, w515297, Set.range_comp, Set.range_comp, hr] at ht
  exact (w852539 ψ b (hp.trans hr.ge)).trans ht

private theorem w892666 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (w772680 (Subtype.val '' (Set.range pos' ∪ Z)) - w772680 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using w852539 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let w838366 : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range w838366 = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := w644302 hG h b w838366 q (hr ▸ hp)
    have h2 := ih _ w838366 hr.le
    rw [hr] at h1
    linarith

theorem w533496 [Nonempty A'] (b : B) {K : Set v297605} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : v297605) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : v297605) ∈ K) :
    ψ.I b pos ≤ w772680 K + (ψ.I b pos' - w772680 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := w892666 hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : w772680 (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ w772680 K := by
    refine w217900 ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem w824565 (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : v297605) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.w573331 hG (F := F.tov412880.v663963 Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [v412880.w153851, F.w749239, dist_comm]
  exact hd a
end

end w357961.v174784.w136327
