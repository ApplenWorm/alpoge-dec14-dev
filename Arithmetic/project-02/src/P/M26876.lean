module
public import P.M90933
import P.M56140

@[expose] public section

namespace w387988.w607049.w618655

open MvPolynomial w439130.V.w618655

theorem w382034 {G : ℕ → ℕ} (hnorm : v074912.v047363 G) (w468319 : v074912.v961944 G)
    (hgen : Field.w955944) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : w991101 T ρ x) (hρ : ∀ i ∉ T, v992012 m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : w440010 w x) (w013895 : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (w159613 : ¬ w536890 (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : v992012 m h) (w713276 : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro w579418
  apply w159613
  have w558888 : w991101 T ρ w := hgen ι K F T ρ w x hw w013895 hx
  have halg : ∀ l, w854558 (G m) (fun t : T => w t) (w l) :=
    w468319 m ι K T ρ w hcard hρ w558888
  let E : w198150 := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, w152520, w954584, w708344⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => w854558.mono (le_max_right _ _) (halg l)) (v992012.mono (le_max_left _ _) hh) w713276
  exact ⟨H, w152520, w954584, w708344 F x hw w579418⟩

end w387988.w607049.w618655
