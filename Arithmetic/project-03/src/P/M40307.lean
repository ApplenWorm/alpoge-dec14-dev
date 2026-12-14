module
public import P.M43957

@[expose] public section

noncomputable section

namespace w439130.w611278

open Complex

private lemma w247658 (M : ℕ) :
    w281611 M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [w281611]

private lemma w813738 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (w281611 M 1) (M ^ 2) := by
  rw [w247658]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma w440054 {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {w183258 : L} (w856923 : IsPrimitiveRoot w183258 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = w281611 M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i w183258) (M ^ 2) := w856923.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (w813738 hM).pow_eq_one
  have w428092 : i (w183258 ^ j) = w281611 M 1 := by rw [map_pow, hj]
  refine ⟨w183258 ^ j, ?_, w428092⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [w428092]
  exact w813738 hM

private lemma w137942 {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = w281611 M k := by
  obtain ⟨k, -, hk, w881811⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← w881811, w281611, mul_div_assoc]

theorem w447517 : w521969 := by
  intro M hM L _ i s ⟨w183258, w856923⟩
  obtain ⟨ζ, hζ, w542722⟩ := w440054 hM i w856923
  obtain ⟨k, hk, w974366⟩ := w137942 hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, w542722⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans w542722.symm), w974366]

end w439130.w611278
