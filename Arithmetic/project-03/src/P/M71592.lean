module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private lemma w838803 {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : w057332 y I) {c : R} (hc : c ≠ 0) :
    w057332 (fun i => c * y i) I := by
  obtain ⟨hcard, w713276, hsum, w159613⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (w713276 i hi), ?_, fun J w513829 w173942 => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (w159613 J w513829 w173942)

private lemma w333578 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, w610528 T (γ i : K)) (n : Fin k → ℤ) :
    w610528 T (w759223 γ n : K) := by
  refine ⟨Units.ne_zero _, fun v w573381 => ?_⟩
  simp only [w759223, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v w573381, one_zpow]

private lemma w851551 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : w610528 T (u : K))
    (hw : w610528 T (w : K)) : w610528 T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v w573381 => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v w573381, hw.2 v w573381, div_one]

theorem w846380 (A : ℕ → ℕ → ℕ) : w239410 A := by
  intro w204088 w328260 K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (w759223 (β j) n : K) with hy
  obtain ⟨P, w159613, hdisj, hcov⟩ := w204088 K (Fin r) y hn
  refine ⟨P, w159613, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ w095346 j hj
  set x : Fin r → K := fun j' =>
    ((w759223 (β j') n / w759223 (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have w652994 : ∀ j' ∈ I, w610528 T (x j') := fun j' _ =>
    w851551 (w333578 (hβ j') n)
      (w333578 (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((w759223 (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have w721212 : w057332 (fun j' => a j' * x j') I := by
    rw [hax]
    exact w838803 (w159613 I hI) (inv_ne_zero (Units.ne_zero _))
  exact w328260 K d hd T r a x I j₀ w095346 hx₀ w652994 w721212 j hj

end w439130.v447140.v804606
