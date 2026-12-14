module
public import P.M57073
public import P.M78663
public import P.M47485
public import P.M62517
public import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w412709

theorem w803655 {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : w854558 m u x) : w854558 m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem w765258 {G G' : ℕ → ℕ} (h : v383889 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.w324033 le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.w324033 (by have := hG.w877084 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, w126701] using h.2 g

end w412709

open w412709 in
theorem w633299 : w412709 := by
  intro hsub w789970 G G' w513829 hT w494155 S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : w767388 G := w513829.1
  have hL : v074912.v602443 G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := w765258 w513829 g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.w324033 hij le_rfl
  obtain ⟨Q, η, hη, hQ, w887682, hspec⟩ := w192698.w778601.w069926 S hG w494155 Γ
  obtain ⟨t, ht⟩ := w192698.w778601.w752993 S Γ
  obtain ⟨H, hH, w158879⟩ := w192698.w778601.w624126 S hsub w789970 Γ t ht hη hQ hspec
  have w573381 : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.w016201 2 _)
  have w981180 : ∀ l, w854558 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have w852951 : ∀ l, w854558 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => w803655 _ (w887682 l)
  obtain ⟨o', z, hz, w035517, hzs⟩ :=
    S.w821454 hL.w129731 hgm hS w573381 Γ.w994966 hQs w981180 w852951
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.w016201 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', w438504, w488974⟩ := S.w987890 hL.dependent hG w573381 hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (w887682 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, w158879, hz, w035517, (S.w588566 _).2 w438504, fun l => (w488974 l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end w387988.w430892
