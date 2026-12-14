module
public import P.M00204
public import P.M63242
public import P.M06974
public import P.M22727

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w363862 (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.w248041 m k (f i)) :
    ∃ g T, w906782 g P T m k f ∧ w461013 g P m k f := by
  classical
  obtain ⟨𝒞⟩ := w874488.w770600 P m k N f hf
  obtain ⟨T, hT⟩ := w475537 P P.x P.w501751
  let ι : Type :=
    (Fin 𝒞.w497879 × Fin 𝒞.w982453 × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have w768197 : w369756 P m k u f := w674203 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := w446889 P u
  obtain ⟨g₂, hg₂⟩ := w446889 P fun i => f i / P.w965591 (P.x ∘ T) ^ m
  choose g₃ hg₃ using w929589 P hT
  choose g₄ hg₄ using fun j => w387994 (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, w579846, w287770⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => w968506 (w579846 b) (hg₃ b),
    fun j => w586498 (w287770 j) (hg₄ j)⟩, hN, fun i => w326829 hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => w326829 hG₁ (hg₁ l), w768197⟩

end w439130.w056610.w794688
