import P.M72197

namespace w439130.w705092.v256363.w438592.w155833.w734115
open w439130.w705092.Order w439130.w705092.v256363 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem w196855 (i : Fin d) : gen i * gen i = (1 : Order.v895175 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem w420163 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.v895175 d) :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private theorem w615115 (i : Fin d) (x : Order.v895175 d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, w196855, one_mul]

private theorem w620155 {e : Sym2 V} {v : V} (h : v ∈ e) : v388146 e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [v388146, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem w449007 {e : Sym2 V} {v : V} (h : v ∉ e) : v388146 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [v388146, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem v828228 (e : Sym2 V) (v : V) : v388146 e (v388146 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [v388146]

private theorem w104136 (e : Sym2 V) (v : V) : v388146 e v ∈ e ↔ v ∈ e :=
  ⟨fun h => v828228 e v ▸ w620155 h, w620155⟩

private theorem w354726 (e : Sym2 V) (v : V) : (v388146 e)⁻¹ v = v388146 e v := by
  rw [Perm.inv_eq_iff_eq, v828228]

private theorem w737370 (e : Sym2 V) (σ : Perm V) (v : V) :
    v388146 (e.map σ) v = σ (v388146 e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [v388146, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem v003604 (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem w298133 (hW : w014962) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.v895175 (d + 2))) (hφ : w151472 a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (v388146 (ε a))) (c : V → Order.v895175 (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.v895175 (d + 2))
    (hg : g ∈ v121055 {a, b}) : ∀ v,
    v380217 ε' v (φ g) = v380217 ε v g ∧ v809484 ε' v (φ g) = (c v)⁻¹ * φ (v809484 ε v g) * c (v380217 ε v g) := by
  have d1 : ∀ e w, v380217 e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, v809484 e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, v380217 e w (gen i) = v388146 (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have w553964 : ∀ e w i, v809484 e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have w293545 : ∀ e w x y, v380217 e w (x * y) = v380217 e (v380217 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, v809484 e w (x * y) = v809484 e w x * v809484 e (v380217 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, v380217 ε' v (φ (gen i)) = v380217 ε v (gen i) ∧
      v809484 ε' v (φ (gen i)) = (c v)⁻¹ * φ (v809484 ε v (gen i)) * c (v380217 ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, w553964, w553964, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, w620155 hA, hφ.2.1]
      · simp [hA, w449007 hA]
    · rw [hφ.2.2.1]
      simp only [w293545, lm, dg, w553964, h1, h2, v003604, w737370, w354726, v828228, w104136]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have w195085 := w620155 hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : v388146 (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, w195085, hc, hφ.2.2.1, w420163, w615115, mul_assoc, w196855]
      · rw [w449007 hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, w196855]
  unfold v121055 at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [w420163]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨w110546, w239942⟩ := ihx v
    obtain ⟨w469865, w667311⟩ := ihy (v380217 ε v x)
    rw [map_mul, w293545, w110546, w469865, w293545, lm, w110546, w239942, w667311, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem w778026 (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.v895175 (d + 2)))
    (hφ : w151472 a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (v388146 (ε a))) (v : V)
    (g : Order.v895175 (d + 2)) (hg : g ∈ v121055 {a, b}) :
    v380217 ε' v (φ g) = v380217 ε v g ∧
      v809484 ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (v809484 ε v g) *
        (if v380217 ε v g ∈ ε b ∧ v380217 ε v g ∉ ε a then gen b else 1) :=
  w298133 hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end w439130.w705092.v256363.w438592.w155833.w734115
