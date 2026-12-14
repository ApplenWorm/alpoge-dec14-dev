module
public import P.M40411
public import P.M11162

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField MvPolynomial

def w636030 {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem w270875 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w248803 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [w270875]
  simp only [hw0]

theorem w941371 {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    w636030 w s t = if s = t then 1 else 0 := by
  rw [w636030, w738511 t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem w277530 {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, w636030 w s j * aeval x (pderiv j (w528699 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [w782690.w266774, map_zero, map_sum, map_mul, w248803 x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w053570 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w407988 N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w w407988 * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x w407988 * w636030 w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, w248803 x w hw0, w248803 x w hw0] at h'

theorem w345726 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (w972207 : Fin (r + 1) → ι) (hxc : ∀ l, x (w972207 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : v963597 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    w439130.w408040.v732650 ρ z (fun l => w636030 w s (w972207 l)) := by
  have w579418 : ∀ i, aeval (fun l => w (w972207 l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← w217461 Z e (fun l => w (w972207 l)) w654995, w064593, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (w972207 l)) p) = aeval z p := fun p => by
    rw [w270875]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [w884877] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, w579418, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (w579418 i)
    simp only [w782690.w266774, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end w387988.w607049.w782690
