import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

namespace w875787

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

lemma w097031 {b : Valuation Ω ℝ≥0} {μ : V → ℝ≥0} {n : ℕ} {w : Fin n → V} (h : w430315 b μ w)
    (i : Fin n) (x : Ω) : μ (x • w i) = b x := by
  have h1 := h (Pi.single i x)
  have h2 : ∑ j, (Pi.single i x : Fin n → Ω) j • w j = x • w i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [h2] at h1
  rw [h1]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
  · by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i x : Fin n → Ω) j)) (Finset.mem_univ i)
    simpa using this

end w875787

open w875787 in
theorem w521675 : w875787 := by
  intro hA w906290 w728376 Ω V _ _ _ b ν W r ξ y hW w159613
  have hW' := w906290 Ω V (Fin r) b ν W ξ hW
  obtain ⟨n, e, c, w477261, hon, w434639, w551031⟩ := (hA.norm Ω V V b).common ν _ W hW hW'
  set ν' : V → ℝ≥0 := ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v) with hν'
  have hle : ∀ v, ν v ≤ ν' v := fun v => le_sup_left
  have hξ : ∀ a v, b (ξ a v) ≤ ν' v := fun a v =>
    le_trans (Finset.le_sup (f := fun a => b (ξ a v)) (Finset.mem_univ a)) le_sup_right
  have he1 : ∀ i, ν (e i) = 1 := fun i => by simpa using w097031 hon i 1
  have hce : ∀ i, ν' (c i • e i) = 1 := fun i => by
    simpa using w097031 w434639 i 1
  have hc1 : ∀ i, b (c i) ≤ 1 := fun i => by
    rw [← w097031 hon i (c i), ← hce i]; exact hle _
  have hc0 : ∀ i, c i ≠ 0 := fun i hci => by
    have h0 := w097031 w434639 i 0
    have h1 := w097031 w434639 i 1
    simp only [hci, zero_smul, smul_zero] at h0 h1
    rw [h0] at h1; simp at h1
  have hbc : ∀ i, 0 < b (c i) := fun i => by
    rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0 i
  set I : Finset (Fin n) := Finset.univ.filter fun i => b (c i) < 1 with hI
  set q := I.card
  let f : Fin q → Fin n := fun j => (I.equivFin.symm j : Fin n)
  have hfI : ∀ j, f j ∈ I := fun j => (I.equivFin.symm j).2
  have hfc : ∀ j, b (c (f j)) < 1 := fun j => by
    have := hfI j; rw [hI, Finset.mem_filter] at this; exact this.2
  have w868156 : ∀ {M : Type} [AddCommMonoid M] (g : Fin n → M), ∑ i ∈ I, g i = ∑ j, g (f j) := by
    intro M _ g
    rw [← Finset.sum_coe_sort I g]
    exact (Equiv.sum_comp I.equivFin.symm (fun x => g x)).symm
  let m : Fin r → Fin q → Ω := fun a j => ξ a (c (f j) • e (f j))
  have hm1 : ∀ a j, b (m a j) ≤ 1 := fun a j => by
    rw [← hce (f j)]; exact hξ a _
  have w028350 : ∀ c' : Fin q → Ω, (∀ j, b (c' j) ≤ 1) → (∀ a, b (∑ j, c' j * m a j) < 1) →
      ∀ j, b (c' j) < 1 := by
    intro c' hc' w387345
    let d : Fin n → Ω := fun i => if h : i ∈ I then c' (I.equivFin ⟨i, h⟩) else 0
    have w641150 : ∀ j, d (f j) = c' j := fun j => by
      simp only [d, hfI j, ↓reduceDIte]
      congr 1
      simp [f]
    have hd : ∀ (w : Fin n → V), ∑ i, d i • w i = ∑ j, c' j • w (f j) := by
      intro w
      rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [d, hi]), w868156]
      simp only [w641150]
    set v := ∑ i, d i • (c i • e i) with w573381
    have hv' : ν' v = Finset.univ.sup fun i => b (d i) := w434639 d
    have w275676 : ν v < 1 := by
      have : v = ∑ i, (d i * c i) • e i := by
        rw [w573381]; simp only [smul_smul]
      rw [this, hon, Finset.sup_lt_iff (by simp)]
      intro i _
      rw [map_mul]
      by_cases hi : i ∈ I
      · have hdi : b (d i) ≤ 1 := by simp only [d, hi, ↓reduceDIte]; exact hc' _
        have hci : b (c i) < 1 := by rw [hI, Finset.mem_filter] at hi; exact hi.2
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hdi) hci
      · simp [d, hi]
    have w041178 : (Finset.univ.sup fun a => b (ξ a v)) < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro a _
      have : ξ a v = ∑ j, c' j * m a j := by
        rw [w573381, hd, map_sum]
        simp only [map_smul, smul_eq_mul, m]
      rw [this]; exact w387345 a
    have hlt : ν' v < 1 := by
      rw [hν', Pi.sup_apply]; exact sup_lt_iff.mpr ⟨w275676, w041178⟩
    intro j
    have := Finset.le_sup (f := fun i => b (d i)) (Finset.mem_univ (f j))
    simp only [w641150] at this
    exact lt_of_le_of_lt this (hv' ▸ hlt)
  obtain ⟨σ, hσ⟩ := w728376 Ω b q r m hm1 w028350
  set D := b (Matrix.of fun i j => ξ (σ i) (e (f j))).det with hD
  set P := b (∏ j, c (f j)) with hP
  have w883164 : P * D = 1 := by
    rw [hP, hD, ← map_mul, ← Matrix.det_mul_row, ← hσ]
    congr 2
    ext i j
    simp [m, map_smul, smul_eq_mul]
  have w215061 : (D : ℝ) ≤ Real.exp y :=
    w159613 q σ (fun j => e (f j)) fun j => ⟨w477261 ▸ Submodule.subset_span ⟨f j, rfl⟩, (he1 _).le⟩
  have w769596 : drop ν ν' W = ∑ j, w553964 (b (c (f j))) := by
    rw [w551031, ← w868156 (fun i => w553964 (b (c i)))]
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
    have : b (c i) = 1 := by
      rw [hI, Finset.mem_filter] at hi
      exact le_antisymm (hc1 i) (not_lt.mp fun h => hi ⟨Finset.mem_univ i, h⟩)
    simp [w553964, this]
  have w418994 : P ≠ 0 := by
    intro h; rw [h, zero_mul] at w883164; exact zero_ne_one w883164
  have w289050 : D ≠ 0 := by
    intro h; rw [h, mul_zero] at w883164; exact zero_ne_one w883164
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast w418994
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast w289050
  have w520152 : ∑ j, w553964 (b (c (f j))) = -Real.log P := by
    rw [hP, map_prod, NNReal.coe_prod, Real.log_prod (fun j _ => by exact_mod_cast (hbc (f j)).ne')]
    simp [w553964, Finset.sum_neg_distrib]
  have w463900 : Real.log P + Real.log D = 0 := by
    rw [← Real.log_mul hP0 hD0]; exact_mod_cast (show Real.log ((P * D : ℝ≥0) : ℝ) = 0 by simp [w883164])
  have w348618 : Real.log D ≤ y := (Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (Ne.symm hD0))).mpr w215061
  rw [w769596, w520152]
  linarith

end w439130.w893729.Loc
