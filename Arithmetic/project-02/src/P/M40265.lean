import P.M59725

namespace w439130.w902588.v581810

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : w267866 L t}
  {c c' : Ω} {l l' : L}

theorem w812382 (l : L) : w623087 b.1 (algebraMap L Ω l) l := by simp [w623087]

theorem w793448 (m : ℤ) : w623087 b.1 (m : Ω) (m : L) := by simp [w623087]

theorem w623087.le (h : w623087 b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.v179990 l)

theorem w623087.add (h : w623087 b.1 c l) (h' : w623087 b.1 c' l') : w623087 b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [w623087, map_add, add_sub_add_comm]

theorem w623087.v121055 (h : w623087 b.1 c l) (h' : w623087 b.1 c' l') : w623087 b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [w623087, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem w623087.mul (h : w623087 b.1 c l) (h' : w623087 b.1 c' l') : w623087 b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [w623087, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.v179990 _) (by simp) h

theorem w623087.v633342 (h : w623087 b.1 c l) (h' : w623087 b.1 c l') : l = l' := by
  by_contra e
  have := h.v121055 h'
  rw [w623087, sub_self, zero_sub, Valuation.map_neg, b.v328374 (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem w623087.v157865 (h : w623087 b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.v633342 (by simpa [w623087] using e)))

theorem w766307 {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, w623087 b.1 (f x) (g x)) :
    w623087 b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [w623087, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : w753444 L} {M : w289150 Ω F S} {X : Frame Ω F} (hM : w887255 X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem w048352 {f : F} (h : w623087 b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.tow398337.w098248]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.w574632 i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.tow398337.w692426 (b.v179990 l) h]

theorem w182671 (c : Ω) (q : F) : M.w393737 X n i (c • q) = b.1 c * M.w393737 X n i q := by
  rw [w289150.w393737, smul_div_assoc, hM.tow398337.w098248, w289150.w393737]

theorem w755185 (h : w623087 b.1 c l) (hq : M.w393737 X n i q ≤ 1) :
    M.w393737 X n i (c • q) ≤ 1 ∧ M.w785338 X n (c • q) i = l • M.w785338 X n q i := by
  simpa only [w289150.w393737, w289150.w785338, smul_div_assoc] using w048352 hM h hq

theorem w735435 (hq : M.w393737 X n i q ≤ 1) (hq' : M.w393737 X n i q' ≤ 1) :
    M.w393737 X n i (q + q') ≤ 1 ∧ M.w785338 X n (q + q') i = M.w785338 X n q i + M.w785338 X n q' i := by
  simp only [w289150.w393737, w289150.w785338, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.w315292 i _ _ hq hq'⟩

theorem w926232 (hq : M.w393737 X n i q ≤ 1) (hq' : M.w393737 X n i q' ≤ 1) :
    M.w393737 X n i (q - q') ≤ 1 ∧ M.w785338 X n (q - q') i = M.w785338 X n q i - M.w785338 X n q' i := by
  simp only [w289150.w393737, w289150.w785338, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.tow398337.w286203 hq hq'⟩

theorem w452376 {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.w393737 X n i (f x) ≤ 1 ∧ M.w785338 X n (f x) i = g x) :
    M.w393737 X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.w785338 X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [w289150.w393737, w289150.w785338, Finset.sum_div] at *
  have := hM.tow398337.w503447 s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem w927731 {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : w430315 b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem w522136 [w030724 Ω F] (w590779 : w738162) (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : w460837 X n b.1 q ≤ s ↔ ∀ i, M.w393737 X n i q ≤ s := by
  simp [(w590779 L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end w439130.w902588.v581810
