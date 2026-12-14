module
public import P.M46695
public import P.M29798
public import P.M09124
public import P.M33830

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w369377 {η l p : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    w080701.w247121 η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [w080701.w247121, w080701.lo, w080701.v579514, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem w547516 (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((w074350 i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : w074350 i < p := by fin_cases i <;> simp [w074350] <;> omega
  have hj : w074350 j < p := by fin_cases j <;> simp [w074350] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [w074350]

theorem w178017.w619619 (w : w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (w743437 : w357961.w560388.v383305 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (w464893 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (w262958 : Measurable U) (w721042 : ∀ μ, U μ ≤ 1)
    (w819670 : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ w258151 γ₂ : ℝ → ℝ≥0, Measurable w258151 ∧ Measurable γ₂ ∧ (∀ μ, (w258151 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), w258151 μ - w080701.v384309 η l = w080701.v034202 η l μ) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.w558781 P w258151 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w558781 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have w054873 := w369377 w458178 hη hl w464893
  have w308160 : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := v036057 (P : ℕ) U with hU'
  have w905378 : Measurable U' := by
    rw [hU']
    unfold v036057
    rw [w743437]
    exact w262958.indicator measurableSet_Ioo
  have w409501 : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold v036057
    by_cases h : μ ∈ w357961.w560388.v383305 (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact w721042 μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have w558965 : w485894 (P : ℕ) U' := ⟨w905378, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact w409501 μ⟩⟩
  have w694337 : ∀ μ ∈ w080701.w247121 η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold v036057
    rw [w743437, Set.indicator_of_mem (w054873 hμ)]
    exact w819670 μ (w598731 w458178 hη w308160 hμ)
  obtain ⟨w258151, γ₂, w021902, w271595, w588720, h2b, w911673, w459568⟩ :=
    w496775 (w.digits P) hP w458178 hη w308160 (fun μ hμ => ⟨(w054873 hμ).1.le, (w054873 hμ).2⟩) w558965 w409501 w694337
  refine ⟨w258151, γ₂, w021902, w271595, w588720, h2b, w911673, fun e₁ e₂ he => ?_⟩
  have w833458 : ∀ v : Fin 3, l.toNNReal • w.w173384 P U (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).v133105 ((w.digits P).w173384 (l.toNNReal • U')
        (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : w369767 (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          w357961.w080701.v642264 e₁ e₂ ((w074350 v : ℕ) : ℤ) := by
        funext ω
        simp [w357961.w080701.v642264]
      rw [h2]
      exact v645675.w926828 he _
    unfold w178017.w173384
    rw [(w.digits P).smul w558965 hu, (w.core P).w460046]
  simp_rw [w833458]
  unfold Core.v133105
  rw [w342852, w459568 e₁ e₂ he]
  · unfold w178017.w558781
    exact (w.core P).w046540 _ _
  · exact w547516 _ (P : ℕ) hP

end w883580
