import P.M96066
import P.M37026
import P.M10030

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w450543 : w621213 := by
  intro hC hG hF hD w493687 w687556 g k d hk
  obtain ⟨c₀, hc₀, w687556⟩ := w687556 k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := w285382 w493687 hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), w084280 _ _⟩
  obtain ⟨M, hM⟩ := hb.w227578 e
  obtain ⟨N, hN⟩ := hb.w227578 h'
  obtain ⟨N', hN'⟩ := hb.w227578 fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', w557112, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := w687556 _ g φ' f' e hA hu.1 hu.2.1 fun a => w887295 hC hV' (Nat.le_add_right _ _)
  have w462571 : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← v435909, map_pow, v435909, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) w462571 hN'
  refine ⟨?_, fun h0 => w172522 hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := w702341 hF hD hA hk hu hb hM (hχ.map ρ) hD' w557112 hg hT
    rw [← hc] at this
    linear_combination (I h).eval₂ ρ T ^ 2 * this
  · rw [hE, eval_mul, eval_map, h0, mul_zero]
  · have hP : ∀ i, (N'.updateRow i (N a)).det =
        Polynomial.C c' * (I (Function.update (fun i => f ^ (i : ℕ)) i (h a))).map ρ := fun i => by
      refine hI _ (Function.update (fun i => f' ^ (i : ℕ)) i (h' a)) _ (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals rcases eq_or_ne j i with rfl | hj
      · simpa using hh a
      · simpa [hj] using pow_mem hf _
      · simpa using hh' a
      · simpa only [Function.update_of_ne hj] using w462571 j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (w932788 hN' (hN a))
    rw [w851885 hx, map_mul, w801214, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end w439130.w705092.w742786
