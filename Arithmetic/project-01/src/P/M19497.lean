module
public import P.M75717

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w994498 {d e : ℕ} {x : w951984 g} (hd : w677134 d x)
    (he : w677134 e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), w677134 k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.v172046 (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := w677134.v450144 hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem w353570 {G : ℕ → ℕ} (hG : w767388 G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w231464 {σ : Type} (b : ℕ) : v992012 b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem w445551 {P : w466598 g M} {d n : ℕ} (hn : 0 < n) {F : w034115 g}
    (hF : w912376 d F) {y : P.η} (hy : P.gen y = n * algebraMap (w034115 g) (w951984 g) F) :
    ∃ W : MvPolynomial P.v185394 ℤ, W.IsWeightedHomogeneous P.v668546 d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.w763552 W = n * algebraMap (w034115 g) (w951984 g) F := by
  by_cases h0 : algebraMap (w034115 g) (w951984 g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : w951984 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (w951984 g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have w713276 : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : w677134 d (P.gen y) := by
      rw [hy]
      exact_mod_cast (w016911 hF).v172046 n
    have hwt : P.wt y = d := w994498 (P.w857739 y) hfr w713276
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.v668546 (Sum.inr y : P.v185394)
    rwa [show P.v668546 (Sum.inr y) = d from hwt] at h

theorem w345450 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M} {s : ℕ}
    (hP : w340785 P s) (w926297 : w131898 g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.v185394 ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g) ∧ v992012 (G^[2] s) (W f)) ∧
      (∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f)) ∧
      ∃ D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2) ∧ v992012 (G^[2] s) (D E)) ∧
        ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.w382262
  choose w045498 hyf using hf
  choose w393202 w716559 using hE
  choose W hW using fun f => w445551 hn (w656840 M f) (hyf f)
  choose D hD using fun E => w445551 hn (w808388 M E) (w716559 E)
  obtain ⟨h1, hs⟩ := w353570 hG s
  have hb : ∀ (V : MvPolynomial P.v185394 ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → v992012 (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact w231464 _
    · exact w721313 h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end w439130.w611278.w808686
