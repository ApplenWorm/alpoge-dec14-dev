module
public import P.M61433

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {x : σ.w420227 → k}

namespace v088177
omit [IsAlgClosed k] [w523590 k K] in
private theorem w244831 (P : v921748 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [w523590 k K] in
private theorem w921462 (P : v921748 k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (w573381 : P.1 v ≤ μ) : P.1 (w853463 d q w u v) ≤ μ ^ d := by
  unfold w853463
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (w244831 P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' w573381 j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem w707804 {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra w713276
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb w713276)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [w523590 k K] in
private theorem Core.w673644 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) (b : Fin 2)
    (j : Fin 3) :
    σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b) j ^ (4 * σ.w095456 + 1) =
      ∑ b', w853463 (3 * σ.w095456 + 1) (w317416 x b j b')
          (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 0)
          (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 1)
          (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 2) *
        (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 0 *
          w853463 (σ.w095456 - 1) (derivative (w399135 x (σ.base b')))
            (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 0)
            (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 1)
            (σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.w095456 := by have := σ.two_le; unfold w095456; omega
  have hb := hc.w761204
  have key := (hb.1.w174153 hb.2.1 σ.w095456 (4 * (4 * σ.w095456 + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, w916766 ξ υ (w399135 x σ.w827718) σ.w095456 (4 * d) (σ.w626054 (w872776 x) c d q) =
      w853463 d q (σ.w462496 ξ υ (w399135 x) (w872776 x) c 0)
        (σ.w462496 ξ υ (w399135 x) (w872776 x) c 1) (σ.w462496 ξ υ (w399135 x) (w872776 x) c 2) :=
    fun c d q => hc.w972234 c d q
  rw [show 4 * (4 * σ.w095456 + 1) = (4 * σ.w095456 + 1) * 4 by ring, w403825] at key
  refine key.trans ?_
  rw [show (4 * σ.w095456 + 1) * 4 = 4 * (3 * σ.w095456 + 1) + (4 + 4 * (σ.w095456 - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.w626054 (w872776 x) (σ.base b') (3 * σ.w095456 + 1)
    (w317416 x b j b') * (w872776 x (σ.s (σ.base b') 0) * σ.w673880 (w399135 x) (w872776 x) (σ.base b'))),
    w204041]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, w595581, w595581, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [w523590 k K] in
private theorem w498038 (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) (c : σ.Γ) :
    σ.w462496 ξ υ (w399135 x) (w872776 x) c 0 *
        w853463 (σ.w095456 - 1) (derivative (w399135 x c))
          (σ.w462496 ξ υ (w399135 x) (w872776 x) c 0)
          (σ.w462496 ξ υ (w399135 x) (w872776 x) c 1)
          (σ.w462496 ξ υ (w399135 x) (w872776 x) c 2) =
      σ.w462496 ξ υ (w399135 x) (w872776 x) c 0 ^ σ.w095456 *
        aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
          (derivative (w399135 x c)) := by
  have hn : 1 ≤ σ.w095456 := by have := σ.two_le; unfold w095456; omega
  have hp := hc.w237724 c
  have hF := hc.w972234 c (σ.w095456 - 1) (derivative (w399135 x c))
  unfold w984198 at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [w777204]
  rw [show 4 * σ.w095456 = 4 + 4 * (σ.w095456 - 1) by omega, w595581]
  rfl

omit [IsAlgClosed k] [w523590 k K] in
theorem Core.w377043 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) (P : v921748 k K) :
    σ.w044132 ξ υ (w399135 x) (w872776 x) (σ.base 0) P ∨
      σ.w044132 ξ υ (w399135 x) (w872776 x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.w095456 := by have := σ.two_le; unfold w095456; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have w783849 := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 w783849)
  have w462571 : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have w759487 := h.w673644 hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.w095456 + 1) ≤
      P.1 (w853463 (3 * σ.w095456 + 1) (w317416 x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * w853463 (σ.w095456 - 1) (derivative (w399135 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra w713276
    simp only [not_exists, not_le] at w713276
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (w462571 _) fun b' _ => w713276 b'
    rw [← w759487, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := w921462 P (3 * σ.w095456 + 1) (w317416 x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := w921462 P (σ.w095456 - 1) (derivative (w399135 x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.w095456 + 1) =
      P.1 (S b j) ^ (3 * σ.w095456 + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.w095456 - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := w707804 hH (mul_le_mul' (hle b' 0) hQ) (w462571 _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine w707804 hQ (hle b' 0) (w462571 _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (w853463 (σ.w095456 - 1) (derivative (w399135 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.w095456 - 1) := by
    refine w707804 (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have w920755 := w498038 hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.w095456 = z * z ^ (σ.w095456 - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at w920755
  have w801643 := mul_left_cancel₀ hS0 w920755
  have w926297 : σ.w044132 ξ υ (w399135 x) (w872776 x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have w573381 := congrArg P.1 w801643
      rw [h3, map_mul, map_pow, h2] at w573381
      exact (mul_eq_left₀ (w462571 _)).1 w573381.symm
  fin_cases b'
  · exact Or.inl w926297
  · exact Or.inr w926297

theorem Core.w643050 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) (c : σ.Γ)
    (s : σ.w380327) : σ.w000012 ξ υ (w399135 x) (w872776 x) s =
      σ.w598524 ξ υ (w399135 x) (w872776 x) c (σ.wt s) (w136368 x c s) :=
  (hc.w531301 c _ (w315895 x c s)).1 (h.transition c s)

theorem Core.w762682 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) (s : σ.w380327) :
    σ.w000012 ξ υ (w399135 x) (w872776 x) s ∈ w943667 k ξ (σ.wt s) :=
  hc.w910019 (h.w377043 hc) (h.w643050 hc _ s)

theorem Core.w740742 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) {c : σ.Γ}
    {P : v921748 k K} (hP : σ.w044132 ξ υ (w399135 x) (w872776 x) c P) :
    w279540 (((4 : ℕ) : ℤ) • w963748 k ξ) (σ.w462496 ξ υ (w399135 x) (w872776 x) c 0) P := by
  have w107972 := hc.w593506 hP (σ.wt (σ.s c 0)) (w136368 x c (σ.s c 0))
  rw [← h.w643050 hc c (σ.s c 0)] at w107972
  have w114966 : σ.w000012 ξ υ (w399135 x) (w872776 x) (σ.s c 0) =
      σ.w462496 ξ υ (w399135 x) (w872776 x) c 0 := by
    change σ.w777204 ξ υ (w399135 x) (σ.wt (σ.s c 0)) _ = σ.w777204 ξ υ (w399135 x) 4 _
    rw [σ.w778034]
  rw [w114966, σ.w778034] at w107972
  unfold w279540
  rw [w107972]
  have w618899 := hc.w284285 c
  have hx := hP.1
  have hy := w001267 P w618899.monic w618899.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c)
    (σ.w225255 ξ υ (w399135 x) (w872776 x) c)) hq
  rw [map_sub, map_mul, map_mul, w618899.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
      (w136368 x c (σ.s c 0))) * P.1 (aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c)
      (σ.w225255 ξ υ (w399135 x) (w872776 x) c) (w062203 x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (w090161 P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (w090161 P hx hy _)))
  rw [hN, one_mul]

end v088177

end w439130.w250134
