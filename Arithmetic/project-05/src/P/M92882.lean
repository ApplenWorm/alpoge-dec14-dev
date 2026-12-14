module

public import P.M41338

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w264258
variable {K : Type} [Field K] {M : w322504.{0} K} (G : w067741 M) {f g : M.tov747052.w775052}

theorem w887587 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.w068013 fun a => G.w061948 (h a)

theorem w026292 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (w521557 G.w912097 ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (w322504.w606456 _ _).1.trans (w322504.w606456 _ _).2

theorem w143452 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [w026292 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem w355193 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := w026292 G ∅ fun d _ => h d

theorem w703568 {s : Set ℤ} (h : v825352 f ≤ v825352 (G.v780494 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (w210015 (G.w020030 s)).1 h, ← mul_assoc, w067741.v780494, G.w459284, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem w656285 {c a : ℤ} (h : v825352 f ≤ G.v269580 c) (ha : c ≤ a) : G.π a * f = 0 :=
  w703568 G (h.trans (G.v255247 c).le) (by simpa using ha)

theorem w041940 {c a : ℤ} (h : v825352 f ≤ G.v494659 c) (ha : a < c) : G.π a * f = 0 :=
  w703568 G (h.trans (G.w390620 c).le) (by simpa using ha)

theorem w100972 (φ ψ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (G.v688623 φ * f * G.v688623 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.v688623 φ * f * G.v688623 ψ) * G.π b = G.π a * G.v688623 φ * f * (G.v688623 ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.w459284, G.w984951, smul_mul_assoc, smul_mul_smul_comm]

theorem w606318 (φ : ℤ → K) (j : ℤ) : Stab (G.v688623 φ) (G.v494659 j) :=
  (G.w388229 _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.w984951]
    exact (v747052.Sub.w245241 _ _ _).trans (G.w773080 hl))

theorem w316146 (i : ℤ) : G.v952861.v269580 i = G.v494659 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.w773080 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [w067741.v952861]))

theorem w654438 (i : ℤ) : G.v952861.π (-i - 1) = G.π i := by simp [w067741.v952861]

theorem w498013 (φ : ℤ → K) : G.v952861.v688623 φ = G.v688623 fun i => φ (-i - 1) := G.w061948 fun i => by
  rw [G.w984951, ← w654438, G.v952861.w984951]

theorem w729955 (i : ℤ) : w322504.w553964 (G.v494659 i) - w322504.w553964 (G.v494659 (i + 1)) = w322504.w553964 (v825352 (G.π i)) := by
  have := w322504.w672522 (G.idem i) (G.w020030 (Set.Ici (i + 1)))
    (w703568 G le_rfl (by simp)) (by rw [G.w936783, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.w537022 i)] at this
  rw [G.w390620, G.w390620, w832570, w832570, w832570, this, add_sub_cancel_right]

theorem w763920 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.v269580 i)) :
    ∃ G' : w067741 M, (∀ i, G'.v494659 i = P i) ∧ ∀ i, G'.v269580 i = G.v269580 i := by
  have w222264 : ∀ i, w322504.w553964 (P i) = w322504.w553964 (G.v494659 i) := fun i => by
    linarith [w322504.w472516 (c i), w322504.w472516 (G.v538817 i)]
  refine w067741.w756381 anti G.v512986 c ?_ ?_ (by simpa only [w222264, w729955] using G.sq)
  · have lim := w694147.w446637 (a := fun i => G.v494659 (-i)) fun i j h => G.w474072 (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.v494659, G.w660976] at lim
    exact w322504.w481802 le_top
      (le_of_tendsto' lim fun i => (w222264 (-i)).ge.trans (w322504.w168669 (le_iSup P (-i))))
  · have lim := w694147.w630051 G.w474072
    rw [G.w914411, w694147.val_bot] at lim
    exact w694147.w974805 (ge_of_tendsto' lim fun i => (w322504.w168669 (iInf_le P i)).trans (w222264 i).le)

section Pair
variable {G} {G' : w067741 M} (h : ∀ i, G'.v269580 i = G.v269580 i)
include h

theorem w672260 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  w656285 G ((G'.w746417 hab).trans (h a).le) le_rfl

theorem w385906 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← w143452 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [w672260 h hd, zero_mul]
  · rw [mul_assoc, w672260 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.tov747052.w775052} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem w100699 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.w061948 fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, w385906 h, one_mul]

theorem w895897 (i : ℤ) : (G.v494659 i).v945542 u = G'.v494659 i := by
  rw [G.w388229]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ w675749 _ _) ?_
  rw [hu]
  exact (congrArg v825352 (w385906 (fun i => (h i).symm) l)).ge.trans (w675749 _ _)

theorem w838190 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, w672260 h hab, zero_mul]

theorem w114258 (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, w385906 h]

omit hu in
theorem w446514 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := w355193 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, w672260 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.w775305 a d hd, zero_mul, zero_mul]
end Pair

end w357961.w080701.w264258
