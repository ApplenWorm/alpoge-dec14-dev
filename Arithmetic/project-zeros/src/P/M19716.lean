module
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w955243

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem w295937 (v : v617641) (Z Z' : Fin (m + 1) → ℤ) : v070966 v (Z + Z') = v070966 v Z + v070966 v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (w846005 m s) Z Z'

private theorem w587559 (v : v617641) (Z Z' : Fin (m + 1) → ℤ) : v070966 v (Z - Z') = v070966 v Z - v070966 v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (w846005 m s) Z Z'

private theorem w743217 (v : v617641) (c : ℤ) (Z : Fin (m + 1) → ℤ) : v070966 v (c • Z) = c • v070966 v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (w846005 m s) c Z

theorem w041351 (v : v617641) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    w694338 v i (x + y) = w694338 v i x + w694338 v i y := by
  funext p
  exact congrFun (w295937 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem w391567 (v : v617641) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    w694338 v i (x - y) = w694338 v i x - w694338 v i y := by
  funext p
  exact congrFun (w587559 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem w740061 (v : v617641) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    w694338 v i (c • x) = c • w694338 v i x := by
  funext p
  exact congrFun (w743217 v c (fun l => x (p.1, l))) p.2

private theorem w051517 (s : ℤ) (w815056 : k ≤ m) (D : w536022 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    v070966 (some s) (fun j => w269484 (m := m) k D (φ, j)) l =
      v070966 (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : v070966 (some s) (fun j => w269484 (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [v070966, w786356, Matrix.mulVec, dotProduct, w846005, w269484, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : v070966 (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [v070966, w786356, Matrix.mulVec, dotProduct, w846005, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem w997289 (s : ℤ) {i : ℕ} (hi : i ≤ k) (w815056 : k ≤ m) {D D' : w536022 κ k → ℤ}
    (h : w694338 (some s) i D = w694338 (some s) i D') :
    w694338 (some s) i (w269484 (m := m) k D) = w694338 (some s) i (w269484 (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [w694338] at e ⊢
  rw [w051517 s w815056 D p.1 p.2 hl, w051517 s w815056 D' p.1 p.2 hl]
  exact e

private theorem w278344 (D : w536022 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    v070966 none (fun j => w269484 (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [v070966, Function.comp, w269484, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem w314386 {i : ℕ} (hi : i + k < m) (D : w536022 κ k → ℤ) :
    w694338 none i (w269484 (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [w694338, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [w278344]
  simp only [hk, ↓reduceDIte]

theorem w716287 {i : ℕ} (hi : m ≤ i + k) (w815056 : k ≤ m) {D D' : w536022 κ k → ℤ}
    (h : w694338 none (i + k - m) D = w694338 none (i + k - m) D') :
    w694338 none i (w269484 (m := m) k D) = w694338 none i (w269484 (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [w694338]
  rw [w278344, w278344]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [w694338, v070966, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end w920300.v193216.w955243
