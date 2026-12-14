import Mathlib
import P.M35800

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726 w733392.w556726.Z w733392.w556726.w649762 w733392.w556726.w123888

noncomputable section

def v454453 (a b : Fin 4 → ℕ) : w704041 := ∏ i, w139685 i ^ a i * w491099 i ^ b i

def w358478 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def w131897 (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ w704041 :=
  Submodule.span ℂ {q | ∃ a b, w358478 J K a b ∧ q = v454453 a b}

theorem w157984 (a b a' b' : Fin 4 → ℕ) : v454453 (a + a') (b + b') = v454453 a b * v454453 a' b' := by
  rw [v454453, v454453, v454453, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem w329364 : v454453 0 0 = 1 := by
  simp [v454453]

theorem w425744 (i : Fin 4) (a b : ℕ) :
    v454453 (Pi.single i a) (Pi.single i b) = w139685 i ^ a * w491099 i ^ b := by
  rw [v454453, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem w583846 {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : w358478 J K a b) :
    v454453 a b ∈ w131897 J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem w544498 (J : Finset (Fin 4)) : Monotone (w131897 J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem w510422 (J : Finset (Fin 4)) (K K' : ℕ) (x y : w704041) (hx : x ∈ w131897 J K) (hy : y ∈ w131897 J K') :
    x * y ∈ w131897 J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [w131897, w131897, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨w350689, w158765⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (w157984 a b a' b').symm⟩
  · simp [(w350689 i hi).1, (w350689 i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := w158765 i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem w155726 (J : Finset (Fin 4)) : (1 : w704041) ∈ w131897 J 0 := by
  rw [← w329364]
  exact w583846 ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem w378496 (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ w131897 J K := by
  have : MvPolynomial.C c = c • (1 : w704041) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (w544498 J (Nat.zero_le K) (w155726 J))

theorem w899631 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : w139685 i ∈ w131897 J 2 := by
  have := w425744 i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine w583846 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem w384416 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : w491099 i ∈ w131897 J 3 := by
  have := w425744 i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine w583846 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem w935238 (J : Finset (Fin 4)) (K : ℕ) (x : w704041) (hx : x ∈ w131897 J K) :
    ∀ n : ℕ, x ^ n ∈ w131897 J (K * n)
  | 0 => by simpa using w155726 J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact w510422 J _ _ _ _ (w935238 J K x hx n) hx

theorem w825907 {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → w704041) (hf : ∀ j ∈ s, f j ∈ w131897 J K) : ∏ j ∈ s, f j ∈ w131897 J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using w155726 J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact w510422 J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem w861663 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ w990159 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem w159392 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ w990159 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem w855752 (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      v454453 (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, v454453, Finset.prod_mul_distrib]
  rfl

theorem w593451 (J : Finset (Fin 4)) (d : ℕ) (b : w704041)
    (hb : b ∈ MvPolynomial.supported ℂ (w990159 J)) (hd : b.totalDegree ≤ d) : b ∈ w131897 J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v w573381 => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [w855752]
  have w211270 : ∀ k, v k ≠ 0 → k ∈ w990159 J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, w573381, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree w573381
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have w713276 : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair w713276]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine w583846 ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (w861663 J i (w211270 _ h))
  · by_contra h
    exact hi (w159392 J i (w211270 _ h))
  · have := hsum i
    simp only
    omega

end

end w733392.w556726.w047935
