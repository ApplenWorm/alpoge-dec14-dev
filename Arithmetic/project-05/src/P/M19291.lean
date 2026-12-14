module
public import P.M66931
public import P.M83746
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750 w439130.w056610.w637777

theorem w225254 : w167865 := by
  classical
  intro G G' w467514 w080602 hC w462405 g P T w982678 F _ y hy
  have hG := w467514.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (w982678.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) w982678.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, w622310⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.v269580 g
  have h2 : G (g + 1) ≤ G^[2] g := hG.v073861 h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.v073861 h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.v073861 h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.w188650 _)
  have w977455 : E.w889322 (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => w968506 (by omega) (w982678.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have w614938 : w133511 (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => w968506 hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact w622310
  obtain ⟨h, w659220, w767044, w167635⟩ := w462405 E _ (Fin (P.M + 1)) P.x hfin.toFinset w977455 P.w501751 w614938
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, w152520, w252779, w387121⟩ := w080602.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w968506 ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.w188650 _)))) (w982678.2.2.1 l)) w659220 w767044
    exact Or.inl ⟨H, w152520, w586498 (w467514.le h4 (by norm_num)) w252779, w387121 F y hy hyh⟩
  · obtain ⟨z, w893298, hzx⟩ := w167635 F y hy hyh
    refine Or.inr ⟨z, fun f hf => w893298 f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact w968506 (Nat.le_succ g) hf

end w439130.w534333
