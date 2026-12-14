import P.M17190
import P.M38448
import P.M21924

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} {n : ℕ}

private lemma w944152 (U : w166840 X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma w143232 [TopologicalSpace X] (U : w166840 X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.v179057 ψ ⊆ U.v179057 (ψ + t • U.α) := by
  rintro f ⟨w499379, zero, w749115⟩
  refine ⟨w499379, zero, lt_of_le_of_lt ?_ w749115⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (w944152 U x)]

theorem w588333 : w926571 := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have w217862 : U.w169128 := hU.1
  have w559697 : U.w026923 U.α := (l.w998366 (n + 1) X U w217862).2.2.2.2.2.2.1
  have w123776 : ∀ a b : ℝ, U.w021741 (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span w559697)))
  have hfin := (l.w329465 (n + 1) X U w217862).2
  obtain ⟨c, hc⟩ := w540352.w157669 l cs.separation U π e hU hπ
  have key := w520609.w879191 (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).v179057 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.v179057 (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.w021741 (φ + ε • U.α) := by simpa using w123776 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.v179057 (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have w211589 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).v179057 (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.v179057 (ψ + (c : ℝ) • U.α)) :=
      hc ψ (w123776 s ε)
    have w990265 : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.v179057 (ψ + (c : ℝ) • U.α) ⊆ U.v179057 (s • (φ + (2 * ε) • U.α)) := by
      rw [← w990265]
      exact w143232 U _ (by linarith)
    have := (hfin _ (w123776 s (2 * ε))).1
    have h3 : dim (U.v179057 (ψ + (c : ℝ) • U.α)) ≤ dim (U.v179057 (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).v179057 (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.v179057 (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).v179057 (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.v179057 (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).v179057 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.v179057 (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.v179057 (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end w439130.w705092.v262492
