import P.M06298
import P.M73893

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

open w777081 v728938 in
theorem w409379 : w810802 := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => w215350 sh hC h hb⟩
  have w512847 := w067503 hC.1
  have hβ : ∀ i b, β i = some b → b ∈ w512847.toFinset := fun i b hb => w512847.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset w512847.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone w512847.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := w292298 A (-∑ i, a i) w512847
    (fun b hb => w512847.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.v288850 (fun _ => z), φ x)
    (fun K hK hd => w511073 sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [w946858, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        w100305 h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [w946858, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        w100305 h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (w640075 s ▸ h0)
  rwa [w640075, ← w273930] at h1

end w439130.w705092.v776857
