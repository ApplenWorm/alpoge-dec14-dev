module
public import P.M56185
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import P.M37170

@[expose] public section

noncomputable section
namespace w883580.w825613

theorem w536109 (γ e : ℝ) (N i : ℕ) : 0 ≤ v872073 γ e N i :=
  w175802.w536109 γ e N i

theorem w333601 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (v872073 γ e N) :=
  w175802.w333601 he N

theorem w841860 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : v872073 γ e N i ≤ v872073 γ e N (i + 1) + max γ 0 :=
  w175802.w841860 he N i

theorem w948347 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : v872073 γ e N i ≤ N / 4 :=
  w175802.w948347 hγ he N i

theorem w394039 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : v872073 γ e N = 0 :=
  w175802.w394039 hγ he N

theorem w879959 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => v872073 (γ μ) e N i :=
  w175802.w879959 hγ e N i

theorem w364302 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * v872073 1 0 N i - e * N ≤ v872073 γ e N i ∧ v872073 γ e N i ≤ γ * v872073 1 0 N i :=
  w175802.w364302 hγ he N i

theorem w200856 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ v872073 1 0 ((4 * j + 2) ^ 3) i - v872073 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  w175802.w200856 j hi

theorem w156699 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |v872073 γ e N i - v872073 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  w175802.w156699 he N i

end w883580.w825613
