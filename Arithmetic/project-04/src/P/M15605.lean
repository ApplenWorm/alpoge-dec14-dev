import P.M69038
import P.M57244

set_option autoImplicit false
noncomputable section
namespace w803620.w475470
open IntermediateField Set
theorem v905798 (w676138 : w803620.w846000) (pow : w803620.w896348) (vec : w803620.w226204) (w190975 : w803620.w224932) : w803620.w781405 := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ w448229 gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι w857491 => ?_⟩
  obtain ⟨w575353, li, top⟩ := w448229
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι w857491
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (w190975 k Ω R fg ge r ψ ⟨w575353, li, top⟩ (Fin s) L ι w857491).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, w684822, tb⟩ := w580646 _ top
  have w785716 : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := w684822 h; ⟨(i, j), q.symm⟩
  have := w785716.fintype
  choose u u' hu using fun a : t => w684822 a.2
  obtain ⟨D, hD, -⟩ := (w676138 Ω R fg t _ tb).1
  have w012213 : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := v537254 ψ ⟨0, w575353⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (w012213 ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => v957874 δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, w575353⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (w732350 (AlgHom.id Ω L) δ).w595371 := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (w857491.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, w821038⟩ := w580646 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (w676138 E L ⟨S, hS'⟩ w _ w821038).1
  refine w821038.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
end w803620.w475470
