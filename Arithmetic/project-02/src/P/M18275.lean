module
public import P.M13269

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix Height
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

namespace w430341

theorem w345359 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    w526300 (rename E P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem w043454 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem w313065 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : v721114 X b P) : v721114 X b (rename E P) :=
  ⟨(w043454 E P).le.trans h.1, (w345359 E P).le.trans h.2⟩

theorem w754882 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem w317146 {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : w439130.w966260.Core.v667774 κ m J t) : w439130.w966260.Core.v667774 κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(w043454 E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [w754882]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem w851258 {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem w969735 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.w868657 q (x ∘ E.symm) (v ∘ E.symm)) : One.w868657 q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem w519825 {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.w360535 x V G) : One.w360535 (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C w819175 => ?_⟩
  have w557112 : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [w557112])
  refine ⟨fun q hq => w557112 ▸ h1 q fun a => w969735 E ?_, fun hb => w557112 ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end w430341

open w430341 in
theorem w170491 : w430341 := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ w083319 hx hV w509353 w513829 hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨w313065 E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ w513829 ?_ (w519825 e E hL)
  · convert w317146 e key using 2
    funext a
    simp [E]
  · unfold w439130.V.v817492.v882934 at w083319 ⊢
    rw [AlgHom.map_det] at w083319 ⊢
    rw [← det_reindex_self e'] at w083319
    convert w083319 using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, w851258]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← w509353 (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← w851258 E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end w439130.V.w121505
