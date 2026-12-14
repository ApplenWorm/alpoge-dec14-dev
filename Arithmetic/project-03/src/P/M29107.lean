module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private lemma w472955 {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : w610528 T x) :
    w610528 T' x :=
  ⟨hx.1, fun v w573381 => hx.2 v fun h => w573381 (hT h)⟩

private lemma w351825 {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : w057332 y I) :
    w057332 z I := by
  obtain ⟨hcard, w713276, hsum, hsub⟩ := hy
  have w513829 : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI w173942 => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (w713276 j hj)
  · rw [w513829 I subset_rfl, hsum, mul_zero]
  · rw [w513829 J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI w173942)

private lemma w518528 {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    w759223 γ n / w759223 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold w759223
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem w045629 : w802005 := by
  classical
  intro w309070 hfinite K _ _ r k a β I j₀ w095346
  choose T hT using fun j : Fin r => w309070 K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ w095346).subset ?_
  rintro ρ ⟨n, w159613, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [w179551, w095346]
  · simp [w179551, hj]
  · simp only [w179551, hj, ↓reduceIte, w518528]
    exact w472955 (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine w351825 (c := ((w759223 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) w159613
    simp only [w179551, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end w439130.v447140.v804606
