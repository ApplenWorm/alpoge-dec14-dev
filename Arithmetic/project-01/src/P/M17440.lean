import P.M11232
import P.M35240

noncomputable section

open Submodule Set

namespace w675311.K

theorem w474091 : w914356 → w696459 → v028199 := by
  intro o hH k E _ _ _ _ n r z D η hF _ w005232 w513829 f
  obtain ⟨C, hC⟩ := w513829
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.w050415 k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := w729738.w370779 z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, w837062⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (w341306.v122109 x)) := subset_span ⟨0, rfl⟩
  refine w729738.v537254 z hF.tb.1 η w005232 (span k (range (w341306.v122109 z))) (span k (range (w341306.v122109 x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 w837062 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact w729738.w369498 hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end w675311.K
