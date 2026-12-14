import P.M38138
import P.M16581

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w631590 (Z : w536022 dep → w453644) : v099498 dep (0 : ι → v998482) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [v099498]

def w565213 (s : Finset (w036615 dep)) (y : ι → v998482) (Z : w536022 dep → w453644) : w536022 dep → w453644
  | (β, false) => if β ∈ s then Z (β, false) + y (w036615.v153197 β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem w819448 (y : ι → v998482) (Z : w536022 dep → w453644) : w565213 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [w565213]

theorem w561079 (y : ι → v998482) (Z : w536022 dep → w453644) : w565213 Finset.univ y Z = v099498 dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [w565213, v099498]

theorem w976782 {s : Finset (w036615 dep)} {β : w036615 dep} (hβ : β ∉ s) (y : ι → v998482) (Z : w536022 dep → w453644) :
    w565213 (insert β s) y Z = w707443.w381272 (β, false) (β, true) (y (w036615.v153197 β)) (w565213 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [w565213, w707443.w381272, hγ, hβ]
    · simp [w565213, w707443.w381272, hγ]
  · simp [w565213, w707443.w381272]

theorem w761848 {P : (w536022 dep → w453644) → Prop} {y : ι → v998482} {Z : w536022 dep → w453644} (base : P Z)
    (step : ∀ V β, P V → P (w707443.w381272 (β, false) (β, true) (y (w036615.v153197 β)) V)) : P (v099498 dep y Z) := by
  rw [← w561079]
  induction (Finset.univ : Finset (w036615 dep)) using Finset.induction_on with
  | empty => rwa [w819448]
  | insert β s hβ ih => exact w976782 hβ y Z ▸ step _ β ih

def w182713 {A : Type} [CommRing A] (y : ι → A) : (w536022 dep → A) →+ (w536022 dep → A) where
  toFun := v099498 dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [v099498]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [v099498, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem w855414 {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (w182713 (dep := dep) y) := fun v =>
  ⟨v099498 dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [w182713, v099498]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem w838611 (hd : ∀ l, dep l ≤ n) (β : w036615 dep) : w036615.v879376 β < n := lt_of_lt_of_le β.2 (hd _)

def w844262 (hd : ∀ l, dep l ≤ n) (β : w036615 dep) : Fin n := ⟨w036615.v879376 β, w838611 hd β⟩

def w506878 (s t : w036615 dep → ℝ≥0) (α : w536022 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem w383210 (hd : ∀ l, dep l ≤ n) (s t : w036615 dep → ℝ≥0) :
    wt dep (n := n) s t = w308083 (fun α => w844262 hd α.1) (w506878 s t) := by
  funext q
  simp [wt, w308083, w939442, w844262, w506878, Fin.ext_iff]

theorem w803443 (hd : ∀ l, dep l ≤ n) (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (j : Fin n) :
    wt dep s t ((β, false), j) = w939442 (w844262 hd β) (s β) j := by
  simp [w383210 hd, w308083, w506878]

theorem w026550 (hd : ∀ l, dep l ≤ n) (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (j : Fin n) :
    wt dep s t ((β, true), j) = w939442 (w844262 hd β) (t β) j := by
  simp [w383210 hd, w308083, w506878]

theorem w406458 (s s' t t' : w036615 dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem w006112 (ξ : ℝ≥0) (s t : w036615 dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem w005382 (hd : ∀ l, dep l ≤ n) {s t : w036615 dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [w803443 hd, w939442] using congrFun h ((β, false), w844262 hd β)
  · simpa [w026550 hd, w939442] using congrFun h ((β, true), w844262 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def w962929 (ϖ : ι) (h1 : dep ϖ = 1) : w036615 dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem w161601 {ϖ : ι} (h1 : dep ϖ = 1) {β : w036615 dep} : w036615.v153197 β = ϖ ↔ β = w962929 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : w036615 dep => b.1.1) e

theorem w667225 (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : w036615 dep → ℝ≥0}
    (hs : ∀ β, s β = if w036615.v153197 β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (w962929 ϖ h1, false) then w939442 (w844262 hd (w962929 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = w962929 ϖ h1 <;> simp [w803443 hd, hs, w161601 h1, hβ, w939442]
  · simp [wt]

end Weights

theorem v571768 {R : w913560} {X : w453644} (h : R.v322820 X R.w195082) {u : v998482} (hu : R.v860484 u)
    (h0 : R.v115716 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.v721114 (u • X) := fun ε hε => by
  refine w707443.w937337 h.v746011 _ ?_
  filter_upwards [w560388.w646996.w104817 (w560388.w646996.w094882 hu) (h0.trans_lt hε),
    w913560.w508728.eventually_ge_atTop 1] with i hi w513829
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) w513829

end w439130.G
