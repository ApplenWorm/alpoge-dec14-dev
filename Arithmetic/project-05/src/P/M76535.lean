module
public import P.M56104
public import P.M76276
public import P.M69208
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049.w726380
open NumberField MvPolynomial w439130.V.w618655

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w316707 : Type} [Fintype w316707]
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {w601201 : T → ι → MvPolynomial ι ℤ} {m w044916 : ℕ}

theorem w323205 (hD : w605312 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (w272242 : x w178794 = algebraMap k F θ)
    (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794)) (w826361 : ∀ t l, v992012 w044916 (w601201 t l))
    (w188873 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (w601201 t l)) (a : Fin ω.g)
    (t : T) : v686540 w J 1 (2 * m + w044916) (w639837 ω o w w972207 a t) := by
  have hr := hD.w849612
  have hc := hD.w735085
  have w639332 : ∀ l, v686540 w J 0 g (aeval (fun l ↦ w (w972207 l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w w178794) (w ∘ w972207)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, w162378, w272242, ← IsScalarTower.algebraMap_apply]
    have hspec := w294349 (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have w349004 : aeval y q = aeval w (rename (fun o' ↦ o'.elim w178794 w972207) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have w679336 : aeval (fun l ↦ w (w972207 l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim w178794 w972207) q) := by
      rw [← w349004]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [w679336]
    exact w606884 (v992012.rename _ hq)
  have w220495 : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), v686540 w J 1 (g + w044916)
      (aeval (fun l ↦ w (w972207 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (w972207 l))) := by
    intro l _
    simpa using (w639332 l).mul (w810298 w826361 w188873 t (w972207 l))
  have hsum := v686540.v078602 Finset.univ w220495
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem w810789 (hD : w605312 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (w272242 : x w178794 = algebraMap k F θ)
    (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794)) (w826361 : ∀ t l, v992012 w044916 (w601201 t l))
    (w188873 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (w601201 t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    v686540 w J n (n * (2 * m + w044916 + n)) (w030988 ω o w w972207 ν I) := by
  have h := v686540.det (M := Matrix.of fun i j ↦ w639837 ω o w w972207 (I i) (ν j))
    (fun i j ↦ w323205 hD hgm o w972207 w178794 w272242 w162378 w826361 w188873 (I i) (ν j))
  simpa [w030988, Fintype.card_fin] using h

end w387988.w607049.w726380
