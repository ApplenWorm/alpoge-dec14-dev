module
public import P.M54019
public import P.M44924
public import P.M18779
public import P.M07964

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
open scoped WithZero

namespace w126703

theorem w034843 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end w126703

theorem w924362 : w126703 := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact w671996.w787316 (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, w745764, hws, hres, hD, hc, w058356⟩ :=
    w126703.w513688 hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, w550570, w941878, w006139⟩ := w126703.w695823 w hπ w745764 hres hD hc w058356
  have w950536 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => w745764 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact w950536 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have w055743 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : w728480 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using w055743)).mpr (hb l)
  let w161881 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have w107972 : ∀ a, w (ω.v080867 a o ξ w161881) ≤ 1 := fun a => by
    rw [w473788.w741879 hρ ho w055743 a w161881]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (w126703.w034843 w hk _ hx _) ?_
    split_ifs with hl
    · exact w941878 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b w055743 l hl) w055743)
    · exact w550570 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (w950536 _) (w107972 a)
  exact (w006139 s hws).not_ge hle

end w387988.w430892
