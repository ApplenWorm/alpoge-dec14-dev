import P.M26994
import P.M85140
import P.M40265
import P.M38775

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w198467 : w785061 := by
  intro w265480 K w293067 cn w942729 rr
  have cl := w265480.w482450
  have w590779 : w738162 := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.w083519 L Ω F t ht X b S M hM.pre
    refine ⟨K.w753029 L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨w942729 L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (w293067 L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.w581873 _ _ _) (w588886.fin cl S n _) fun q hq w573381 => by
        simp only [← div_eq_mul_inv] at w573381 ⊢
        exact w942729 L Ω F t ht X b S M hM.pre n E hE q hq w573381).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨w590779, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.w234658
  have d0 : ∀ i, ((0 : ∀ i, v211053 L (S.K i)) i).v957260 = 0 := fun i => by simp [v211053.v957260]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).v957260 = n * (2 * w236986 Ω F - 2) := by rw [add_zero, v211053.w276862, cl.w350606]
  have w694113 := cl.w556807 Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (w522136 hM w590779 ht hg (by omega) hq 1).2 h1, h2⟩

end w439130.w902588.w880667
