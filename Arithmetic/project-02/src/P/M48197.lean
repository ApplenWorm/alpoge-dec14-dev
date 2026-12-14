import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588.w233393

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem w036645 {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem w503682 {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem w046315 {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem w737533 {m : ℕ} (w858821 : w426322) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : w430315 b ν E) (hF : w430315 b ν' F) (w845739 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    w553964 (w907786 Ω ν u) - w553964 (w907786 Ω ν' u) + w553964 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have w090448 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    w430315.v361618 (u i) (w845739 ▸ hu i)
  have w295084 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    w430315.v361618 (u i) (hFs ▸ hu i)
  choose g hg using w090448
  choose h hh using w295084
  have w922449 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply w036645 hF.v548843
    rw [← w503682 F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have w357609 : w907786 Ω ν u = b (Matrix.of g).det := by
    rw [← w858821 Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have w498977 : w907786 Ω ν' u = b (Matrix.of h).det := by
    rw [← w858821 Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := w046315 (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [w922449, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have w595136 : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [w357609, w498977, hm, map_mul, w309752 hg0 w595136]
  ring

theorem v652828 {m : ℕ} (w858821 : w426322) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : w430315 b ν E) (hF : w430315 b ν' F) (w845739 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + w553964 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := v885827.v596929 hE w845739
  have : FiniteDimensional Ω W := v885827.v245173 ⟨m, E, w845739, hE⟩
  obtain ⟨hli, -⟩ := w621096 W
  have hmem := w936693 W
  unfold drop
  revert hli hmem
  generalize v929462 W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact w737533 w858821 hE hF w845739 hFs N hN u hmem hli

theorem w478677 {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : w430315 b ν (Fin.append e e')) : w430315 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem v743440 {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end w439130.w902588.w233393

namespace w439130.w902588

open Module w233393
open scoped NNReal

theorem w637256 : w046124 := by
  intro hSub w858821 _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, w782158⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, w466750⟩ := hSub Ω V b ν' W W' hν' hle
  have w100582 := w478677 w782158
  have w583939 := w478677 w466750
  have hr : r₁ = r := by
    rw [← v885827.v596929 w583939 hf, v885827.v596929 w100582 he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← v885827.v596929 w466750 hF, v885827.v596929 w782158 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with w730890
  set F := Fin.append f f' with w517647
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    w430315.v361618 (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have w595136 : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := w430315.v361618 (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply w036645 w466750.v548843
      rw [← hN]
      simp only [w730890, w517647, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using w595136 i j
  have w557112 : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [w730890, w517647, Fin.sum_univ_add, Fin.append_left, Fin.append_right, w595136, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := v652828 w858821 w782158 w466750 hE hF N hN
  obtain ⟨hW', -⟩ := v652828 w858821 w100582 w583939 he hf A hA
  rw [w557112] at hd hW
  have w671926 : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, w309752 w671926 hD0] at hW
  have w023342 : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [w730890]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [w730890] using w782158.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [w730890, Fin.append_right] at this
      rw [this]
      exact w466750 _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have w700477 : w553964 (c⁻¹ ^ s₁) ≤ w553964 (b D.det) := w599189 (pos_iff_ne_zero.mpr hD0) (v743440 D _ w023342)
  rw [w814998, w012748] at w700477
  rw [v885827.v596929 w782158 hE, v885827.v596929 w100582 he]
  push_cast
  linarith

end w439130.w902588
