import P.M60859
import P.M09079

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def w128158 (l : w110100) {U : w166840 Y n} (hU : U.w169128) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.w418478 f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem w316449 {T : w166840 Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.w750543 fun z => f (q z)) (ht : T.w750543 t) (Q : S[X]) :
    T.w750543 fun z => Q.eval₂ (w021680 S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem w488356 : w490095 := by
  intro l e w357546 du w857491 fb w398963 g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := w719150 e w357546 du hg (w128158 l.w998366 hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D w618899 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (w021680 _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, w713276, w976298⟩ := w398963 _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ w713276 z hz)
  have ht : T.w750543 fun z => z.2.1 := by simpa [hp] using ((l.w998366 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := w316449 (S := w128158 l.w998366 hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (w021680 _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (w021680 _ z.1) z.2.1
  have hh : ∀ i, T.w750543 (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((w857491 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := w241722 e.w474180 e.w918602 (e.w340082.1 g _ (hC x).1) hk (w618899 x).1
    (w618899 x).2.1 (hC x).2.2.2 hx (w618899 x).2.2.1 hp w976298 fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (w618899 x).1 (w618899 x).2.1 (ha x) hM hF hbij
    ((l.w998366 1 _ _ hF).2.2.1 _ _ (hT.w088845 l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.w223109 l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (w363010 U T Prod.fst z.1).p z 0 = z.2.1 := by simp [w363010, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end w439130.w705092.w303889
