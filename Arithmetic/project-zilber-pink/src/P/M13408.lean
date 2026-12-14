import P.M69035
import P.M04007

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888
open w357961.w080701 (w630197)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def w486140 (y : V → ι → v608917 p) : w689164 (w667447 ι V) → Finset (ι → v608917 p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => w486140 y x ∪ w486140 y x'
  | .inf x x' => w486140 y x ∪ w486140 y x'

private theorem w676678 (y : V → ι → v608917 p) {q : w667447 ι V → Prop} {s : Finset (ι → v608917 p)} :
    ∀ {x : w689164 (w667447 ι V)}, x.v783589 q → w486140 y x ⊆ s →
      x.v783589 fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [w486140])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨w676678 y hx.1 (fun _ h => hs (by simp [w486140, h])),
      w676678 y hx.2 (fun _ h => hs (by simp [w486140, h]))⟩
  | .inf _ _, hx, hs => ⟨w676678 y hx.1 (fun _ h => hs (by simp [w486140, h])),
      w676678 y hx.2 (fun _ h => hs (by simp [w486140, h]))⟩
end Points

theorem w920498 : w213254 := by
  classical
  intro w414210 w579418 w107972 w218117 w451795 ι _ _ dep n k w713276 w578199 w651975 ε hε w316566 w326978 w839977 A ρ v₀ σ₀ hA w573381 par
  have hne' : Nonempty (G.w036615 dep) := ⟨⟨(w713276.some, 0), (w578199 w713276.some).1⟩⟩
  set b : ℝ := (Fintype.card (w846893.v973332 dep) : ℝ)
  have w676305 : 100 * (b + 1) * ε ≤ 1 := w326978
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, w282952, w006770, w238084, w834049, ok, w907786⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := w439130.E.w497490.w389570 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have w376122 : P.Δ = ε * P.N := w834049 ▸ ok.w339360
  have w469651 : P.R + P.Δ + 3 ≤ p := by
    rw [w238084, w376122, w006770, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (w578199 i).2
  have base : ∀ (d : w704127 ζ (σ ^ 2) (w957165 dep) E) (D : ℕ) (m : v974137 d.w281695 P D) (h : v352836 p (dep := dep) m.a.T D P.N),
      w640548 ξ E (w740474 dep p) σ ⟨A, ε, hA, hε⟩ = (G.w502557 d ok w469651 h).X.w702372 (G.w502557 d ok w469651 h).P := by
    intro d D m h
    rw [(w579418 dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ w919496.rel (G.w762771.w224430 d hne' w282952) (G.w762771.w156008 d hne' w282952 w006770 w376122)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := w414210 dep p W n ζ ξ (σ ^ 2) l E P ok w469651 ∅ hp2 hdn hC hU
    let S := G.w502557 d ok w469651 h
    have w305471 := (abs_le.1 S.w391641).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [w834049]; nlinarith
    have pos : 0 ≤ P.r * volume.real (w790592 (w846893.v973332 dep) P.N) := w573381.le.trans w907786
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (w790592 _ P.N))) ≤
      S.X.w702372 S.P - P.r * volume.real (w790592 _ P.N) at w305471
    nlinarith
  · obtain ⟨d, D, m, h, w495259⟩ := w414210 dep p W n ζ ξ (σ ^ 2) l E P ok w469651 (w486140 y x ∪ w486140 y x') hp2 hdn
      hC hU
    let S := G.w502557 d ok w469651 h
    have pr : ∀ a : w667447 ι V, (a.v364617 k ∧ ∀ v T θ, a = .t v T θ → y v ∈ w486140 y x ∪ w486140 y x') →
        w496447 S ((G.w816080.S dep ⟨A, ε, hA, hε⟩ (G.w984794 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (w130487 ξ E (w740474 dep p) σ)) (v753862 p dep P.N y a) := fun a ha =>
      w218117 dep p W n ζ ξ (σ ^ 2) l E d P ok w469651 D m h ⟨A, ε, hA, hε⟩ σ k y a w579418 w107972 hC w578199 w282952 w006770 w376122 ha.1
        fun v T θ e hT => w495259 _ (ha.2 v T θ e) T hT
    have key := w451795 dep S ((le_of_eq w834049).trans w316566) (w667447 ι V)
      (fun a => (G.w816080.S dep ⟨A, ε, hA, hε⟩ (G.w984794 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (w130487 ξ E (w740474 dep p) σ)) (v753862 p dep P.N y) x x'
      ((w676678 y hx Finset.subset_union_left).mono pr)
      ((w676678 y hx' Finset.subset_union_right).mono pr)
    have w069046 : w816080.N ⟨A, ε, hA, hε⟩ * σ = P.N := w006770.symm
    simp only [w914613, w957111, w689164.w979088]
    rw [w069046, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.w309776.le)
    change w439130.E.w497490.w981723 (w439130.E.w497490.o097893 dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [w834049]
    have hw' : ((w756867 x : ℝ) + w756867 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (w756867 x : ℝ) + w756867 x' := by positivity
    rcases le_or_gt 0 (w439130.E.w497490.w981723 (w439130.E.w497490.o097893 dep)) with w819175 | w819175
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' w819175) hε.le).trans w839977
    · have : w439130.E.w497490.w981723 (w439130.E.w497490.o097893 dep) * ((w756867 x : ℝ) + w756867 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg w819175.le hw0) hε.le
      exact this.trans (by positivity)

end w439130.w906888.w731238.w893160
