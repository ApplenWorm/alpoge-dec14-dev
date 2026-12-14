module
public import P.M47820
public import P.M64495

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial w439130.V.w618655


open w932462 in
theorem w923576 : w932462 := by
  intro hAC hIS G G' w513829 hT hRS w190408 w226031 w094850 S g θ hS K₀ _ _ _ _ Z w737203 ζ T₀ w512847 w336062 Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, w024234, w592256⟩ :=
    w392330 hAC hIS w513829 hT hRS w190408 w226031 S g θ hS K₀ Z w737203 ζ T₀ w512847 w336062 Ω C P o ξ Γ
  have w759487 : id ≤ G := fun x => w398365 w513829.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le w759487 (Nat.zero_le 3) g
  obtain ⟨N, s, w660904, hN, hs, hcov⟩ :=
    w094850 S (G^[3] g) θ (w730385 hg3 hS) K₀ Z w737203 ζ T₀ (w096332 hg3 w512847) w336062 q hqb w024234
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ (s j))).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => w592256 (s j) (w660904 j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn w396298 hy hyS w492350 w598112 using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, w396298 _, hy _, hyS _, w492350 _⟩, fun O hE w509855 => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ w967015 w513829 (by have := w954075 w513829.1 g; omega))))
  · obtain ⟨j, hj⟩ := w714444 S P ξ Γ.w994966 O hE w509855 s w737203 q hcov
    have w138800 : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, w138800⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact w598112 ⟨j, w138800⟩ O hE hj

end w387988.w430892
