module
public import P.M41338

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w264258
variable {K : Type} [Field K] {M : w322504.{0} K} (G : w067741 M) {f g : M.tov747052.w775052}

theorem w887587 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.w068013 fun a => G.w061948 fun b => h a b

theorem w355193 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine w521557 G.w912097 (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (w322504.w606456 _ _).1.trans (w322504.w606456 _ _).2

theorem w026292 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine w355193 G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.w251827 hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.w775305 c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem w143452 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (w026292 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem w703568 {s : Set ℤ} (h : v825352 f ≤ v825352 (G.v780494 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (w210015 (G.w020030 s)).1 h, ← mul_assoc, w067741.v780494, w067741.w459284]
  simp [ha]

theorem w656285 {c a : ℤ} (h : v825352 f ≤ G.v269580 c) (ha : c ≤ a) : G.π a * f = 0 :=
  w703568 G (h.trans (G.v255247 c).le) (by simpa using ha)

theorem w041940 {c a : ℤ} (h : v825352 f ≤ G.v494659 c) (ha : a < c) : G.π a * f = 0 :=
  w703568 G (h.trans (G.w390620 c).le) (by simpa using ha)

theorem w100972 (φ ψ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (G.v688623 φ * f * G.v688623 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.w459284, smul_mul_assoc]
  rw [mul_assoc _ (G.v688623 ψ), G.w984951, mul_smul_comm, smul_smul]

theorem w606318 (φ : ℤ → K) (j : ℤ) : Stab (G.v688623 φ) (G.v494659 j) := by
  refine G.w522434 (fun i => ?_) φ
  show (G.v494659 j).v945542 (G.π i) ≤ G.v494659 j
  rw [G.w388229]
  refine iSup₂_le fun l hl => ?_
  rw [G.w425475]
  split_ifs
  exacts [G.w773080 (by omega), (w305339.2 rfl).trans_le bot_le]

theorem w316146 (i : ℤ) : G.v952861.v269580 i = G.v494659 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.w773080 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [w067741.v952861]))
theorem w654438 (i : ℤ) : G.v952861.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem w498013 (φ : ℤ → K) : G.v952861.v688623 φ = G.v688623 fun i => φ (-i - 1) := G.v952861.w061948 fun i => by
  simp [w067741.w984951, w067741.v952861]

theorem w729955 (i : ℤ) : w322504.w553964 (G.v494659 i) - w322504.w553964 (G.v494659 (i + 1)) = w322504.w553964 (v825352 (G.π i)) := by
  rw [G.w390620, G.w390620, w832570, w832570, w832570, eq_add_of_sub_eq (G.w537022 i),
    w322504.w672522 (G.idem i) (G.w020030 (Set.Ici (i + 1))) (by simp [w067741.v780494, w067741.w459284])
      (by simp [w067741.w936783])]
  ring

theorem w763920 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.v269580 i)) :
    ∃ G' : w067741 M, (∀ i, G'.v494659 i = P i) ∧ ∀ i, G'.v269580 i = G.v269580 i := by
  have w222264 : ∀ i, w322504.w553964 (P i) = w322504.w553964 (G.v494659 i) := fun i => by
    linarith [w322504.w472516 (c i), w322504.w472516 (G.v538817 i)]
  have small : ∀ H : w067741 M, Tendsto (fun i => w322504.w553964 (H.v494659 i)) atTop (𝓝 0) := fun H => by
    simpa only [H.w914411, w322504.w230914, w322504.w629957] using w694147.w630051 H.w474072
  refine w067741.w756381 anti G.v512986 c ?_ ?_ (by simpa only [w222264, w729955 G] using G.sq)
  · refine top_le_iff.1 (w322504.w372272 (small G.v952861) (.of_forall fun i => ?_))
    rw [w067741.w367837, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact w694147.w974805 (ge_of_tendsto (small G)
      (.of_forall fun i => (w322504.w168669 (iInf_le P i)).trans (w222264 i).le))

section Pair
variable {G} {G' : w067741 M} (h : ∀ i, G'.v269580 i = G.v269580 i)
include h

theorem w672260 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  w656285 G ((G'.w746417 hab).trans (h a).le) le_rfl

private theorem w298555 {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  w656285 G' ((G.w746417 (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem w385906 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (w143452 G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [w672260 h hd]
  · simp [mul_assoc, w298555 h hd]

variable {u w : M.tov747052.w775052} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem w100699 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.w061948 fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, w385906 h]

theorem w895897 (i : ℤ) : (G.v494659 i).v945542 u = G'.v494659 i := by
  obtain ⟨w, hw⟩ := G'.v378646 G.π
  have w112488 := w322504.w472516 (G'.v538817 i)
  rw [h i] at w112488
  refine w322504.w481802 ?_ ?_
  · rw [G.w388229]
    exact iSup₂_le fun l hl => by rw [hu]; exact (w675749 _ _).trans (G'.w773080 hl)
  · calc w322504.w553964 (G'.v494659 i) = w322504.w553964 (((G.v494659 i).v945542 u).v945542 w) := by
          rw [← v747052.Sub.w135733, w100699 h hu hw, v747052.Sub.w830938]
          linarith [w322504.w472516 (G.v538817 i)]
      _ ≤ _ := w322504.w047163 _ _

theorem w838190 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, w672260 h hab, zero_mul]
theorem w114258 (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, w385906 h]

omit hu in
theorem w446514 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine w355193 G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.w775305 a d (by omega)]
  · simp [mul_assoc, w298555 h hd]
end Pair

end w357961.w080701.w264258
