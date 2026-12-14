module
public import P.M51548

@[expose] public section

namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655

namespace w499161

theorem w903527 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : v992012 g H) : v992012 g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem w586498 {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : v992012 g H) :
    v992012 g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end w499161

open w499161 in
theorem w935446 : w499161 := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, w586498 hg (w903527 (Option.map_injective he) w954584), ?_⟩
  · exact fun h => w152520 (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have w990265 : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, w990265]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, w708344, map_zero] at h
    exact h.symm

end w439130.v262029.w374723.w838338
