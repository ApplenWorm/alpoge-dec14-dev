import P.M89480
import P.M27908
import P.M08883

set_option autoImplicit false
noncomputable section
namespace w803620.w326398
open Filter MvPolynomial Set IntermediateField GT w803620.w301416

theorem w136255 : w803620.w712246 := by
  intro sub _ w002935 w678970 w609940 k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := w678970 k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := w083519 fg v
  obtain ⟨W, inj, w327204, w492572⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, w909576 k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb w277002 hW using fun n => (hV (W n) (w327204 n)).elim fun E p => v957874 (p.1.trans le) p.2 (w492572 n)
  obtain ⟨δ, d, T, hT, hξ⟩ := w091818 (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, w570789, h, hk, hy, top'⟩ := w313267 k (B := fun _ => K) fun _ => ξ
  have w350689 (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := v076777 (B := fun _ => K) (ξ := fun _ => ξ) w570789 ρ h w350689 hb1 w277002 hy
  have f := v288850 (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) w350689 hb1 w277002 none
    (fun _ => rfl) hη
  have g := w448990 (B := fun _ => K) sub w002935 l w570789 ρ h hk hη f (fun i => .inr (some i)) hW w327204
  obtain ⟨j, hj, fr⟩ := w590595 l w570789 ρ h hk top hy top'
  obtain ⟨C, e⟩ := w609940 k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := w118672 l w570789 ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end w803620.w326398
