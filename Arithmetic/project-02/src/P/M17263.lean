import P.M74058
import P.M01291

namespace w439130.w285463.v296206
open w705092 Module w494574.v383891

theorem v969489 : w006172 :=
  have pull := w738162.w540423 w541206.v476208.v205952
  w652370.w105203 w738162.w254182
    (w652370.w543430 pull w738162.w878526 w652370.w949876 w652370.clear)
    (w652370.w572249 pull w738162.w353407 w738162.w106657 w738162.w227473 w652370.clear)

theorem w228241 (hG : v861911.w037467) (hE : w931699) : w645567 := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.w532696 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.w307904 F P j hj
  have := w494574.v211053.w598478 hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, w573381, hk⟩ := w064620 hG hE σ hj hI
  have w328243 : w738162.w060579 g (w801563 j') := by
    rw [L.ring, ← hgen]
    exact (w652370.w023574 hG.cells w738162.w254182 F E _ 0 _ Fin.elim0 hA.2).1
  have key := v969489 E g n m _ χ _ hg hm w328243 (w686667 w738162.w254182 L.ring hA.2.1 hk
    (h F P j I S hd hgen ((w261441 hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.w183937 E σ.C σ.x j' n m σ.y χ _ L.above hm w573381]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have w125541 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [w125541, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem w347142 : w737058 → v861911.w037467 → v861911.w836271 → w645567 := fun s hG _ =>
  w228241 hG (s.w737089 hG.tow486896 (s.w084465 hG.tow486896))

end w439130.w285463.v296206
