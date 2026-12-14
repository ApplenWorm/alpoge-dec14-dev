module
public import P.M53450
public import P.M79224
public import P.M41602
public import P.M21709

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.w380327 → k[X][Y]}

omit [IsAlgClosed k] [w523590 k K] in
private theorem w778587 (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    w853463 d q (a / t) (b / t) (c / t) = w853463 d q a b c / t ^ d := by
  simp only [w853463, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace v088177

omit [IsAlgClosed k] [w523590 k K] in
theorem v420879.w915059 (h : σ.v420879 ξ υ G N) : σ.w163507 ξ υ G N := by
  refine ⟨fun c => (h.w667821 c).w284285.monic, h.natDegree_eq, fun c => ?_, fun c => (h.w667821 c).v915263.1,
    fun c => (h.w667821 c).w284285, fun c => (h.w667821 c).w346957, h.w598979, h.w739604⟩
  have := (h.w667821 c).w639936
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [w523590 k K] in
theorem w163507.w761204 (h : σ.w163507 ξ υ G N) :
    w309741 ξ υ (G σ.w827718) ∧ w903725 k ξ ∧ aevalAeval ξ υ (derivative (G σ.w827718)) ≠ 0 := by
  have hp := h.w284285 σ.w827718
  have hs := h.w346957 σ.w827718
  rw [h.w598979, h.w739604] at hp
  rw [h.w598979] at hs
  exact ⟨hp, hs, hp.w417036.2 hs⟩

omit [IsAlgClosed k] [w523590 k K] in
private theorem w163507.w049179 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [w462496, w777204, w916766, e, zero_div]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w163507.v335169 (h : σ.w163507 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.w462496 ξ υ G N c j / σ.w462496 ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.w761204.2.2
  have h2 := h.w049179 c
  simp only [w462496, w777204, w916766]
  field_simp

omit [IsAlgClosed k] [w523590 k K] in
private theorem w163507.w895139 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    σ.w940468 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.v335169 c 1

omit [IsAlgClosed k] [w523590 k K] in
private theorem w163507.w690688 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    σ.w225255 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.v335169 c 2

omit [IsAlgClosed k] [w523590 k K] in
private theorem w163507.w320715 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.w673880 G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.w095456 - 1) *
      aevalAeval (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (derivative (G c)) :=
  w561856 (h.w895139 c) (h.w690688 c) (h.w639936 c).v367928

private theorem w163507.w858778 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.w779542 G N c) = aevalAeval ξ υ (derivative (G σ.w827718)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * w093574 k ξ (σ.w940468 ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.w761204
  have hD : ∀ u, aevalAeval ξ υ (w076590 (G σ.w827718) u) =
      aevalAeval ξ υ (derivative (G σ.w827718)) * w093574 k ξ (aevalAeval ξ υ u) := fun u => by
    have := w702420 (w093574 k ξ) hp.aeval_eq_zero u
    rwa [w853243 hξ, mul_one] at this
  have ha := h.w895139 c
  have hx := congrArg (w093574 k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [w779542, w134753, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.w827718)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.w827718)) * w093574 k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem w923761 (σ : v088177) : σ.w095456 = (σ.w095456 - 1) + 1 := by
  have := σ.two_le
  unfold w095456
  omega

theorem w163507.w531301 (h : σ.w163507 ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : w856334 (w * σ.w095456 ^ 2) u') :
    σ.v601116 G N c w u u' ↔ σ.w777204 ξ υ G w u = σ.w598524 ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.w761204
  have hd := h.w049179 c
  have hgy : aevalAeval (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.w284285 c).w417036.2 (h.w346957 c)
  rw [v601116, ← hp.w316870, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.w320715 c, h.w858778 c,
    w561856 (h.w895139 c) (h.w690688 c) hu', w777204, w598524, w916766]
  obtain ⟨m, hm⟩ : ∃ m, σ.w095456 = m + 1 := ⟨_, σ.w923761⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem w163507.w971974 (h : σ.w163507 ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.w598524 ξ υ G N σ.w827718 w u = σ.w777204 ξ υ G w u := by
  rw [w598524, h.w598979, h.w739604, w853243 h.w761204.2.1, one_pow, mul_one]

theorem w163507.w593506 (h : σ.w163507 ξ υ G N) {c : σ.Γ} {P : v921748 k K}
    (hP : σ.w044132 ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.w598524 ξ υ G N c w u) =
      P.1 (aevalAeval (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) u) * WithZero.exp (((w : ℤ) • w963748 k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.w761204
  have hxc := h.w346957 c
  have hD : w093574 k ξ (σ.w940468 ξ υ G N c) ≠ 0 := (w646193 hξ).1 hxc
  have h0 : w084503 k (σ.w940468 ξ υ G N c) P = 0 :=
    w966096.w098695 hP (h.monic c) (h.w284285 c).aeval_eq_zero (h.w284285 c).w477668
  have w157548 := congrArg (fun D : w385141 k K => D P) (w101210 hξ hxc)
  simp only [Finsupp.add_apply, w042603, w038727 hxc, h0] at w157548
  have w573381 : P.1 (w093574 k ξ (σ.w940468 ξ υ G N c)) = WithZero.exp (w963748 k ξ P) := by
    rw [v921748.w719894 P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [w598524, w916766, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, w573381,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem w163507.w910019 (h : σ.w163507 ξ υ G N)
    (hcov : ∀ P : v921748 k K, σ.w044132 ξ υ G N (σ.base 0) P ∨ σ.w044132 ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.w777204 ξ υ G w u = σ.w598524 ξ υ G N (σ.base 1) w u') :
    σ.w777204 ξ υ G w u ∈ w943667 k ξ w := by
  rw [w943667, w459524]
  intro P
  have key : ∀ c, σ.w044132 ξ υ G N c P → ∀ v,
      P.1 (σ.w598524 ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • w963748 k ξ) P) := by
    intro c hc v
    rw [h.w593506 hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := w001267 P (h.monic c) (h.w284285 c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (w090161 P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.w971974]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [w523590 k K] in
theorem w163507.w237724 (h : σ.w163507 ξ υ G N) (c : σ.Γ) :
    σ.w777204 ξ υ G (4 * σ.w095456) (N (σ.s c 0) * σ.w673880 G N c) =
      w984198 (σ.w462496 ξ υ G N c) (G c) := by
  have hy0 := h.w761204.2.2
  rw [w984198, h.natDegree_eq c, w777204, w916766, map_mul, h.w320715 c]
  simp only [w462496, w777204, w916766]
  obtain ⟨m, hm⟩ : ∃ m, σ.w095456 = m + 1 := ⟨_, σ.w923761⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [w523590 k K] in
theorem w163507.w972234 (h : σ.w163507 ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.w777204 ξ υ G (4 * d) (σ.w626054 N c d q) =
      w853463 d q (σ.w462496 ξ υ G N c 0) (σ.w462496 ξ υ G N c 1) (σ.w462496 ξ υ G N c 2) := by
  have hy0 := h.w761204.2.2
  simp only [w462496, w777204, w916766, w626054, w270250]
  rw [w778587 _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [w523590 k K] in
theorem w804182 {N' : σ.w380327 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.w462496 ξ υ G N' = σ.w462496 ξ υ G N := by
  funext c j
  simp only [w462496, hN]

omit [IsAlgClosed k] [w523590 k K] in
theorem v420879.congr (h : σ.v420879 ξ υ G N) {N' : σ.w380327 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.w000012 ξ υ G N' s ∈ w943667 k ξ (σ.wt s)) : σ.v420879 ξ υ G N' := by
  have e : σ.w462496 ξ υ G N' = σ.w462496 ξ υ G N := w804182 hN
  refine ⟨h.w858492, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.w595605⟩
  · rw [e]
    exact h.w667821 c
  · simp only [w940468, e]
    exact h.w598979
  · simp only [w225255, e]
    exact h.w739604
  · simp only [w044132, w940468, w225255, e]
    exact h.cover P

end v088177

omit [IsAlgClosed k] [w523590 k K] in
theorem w595581 (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    w916766 x y G n (w + w') (u * u') = w916766 x y G n w u * w916766 x y G n w' u' := by
  rw [w916766, w916766, w916766, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [w523590 k K] in
theorem w403825 (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    w916766 x y G n (m * w) (u ^ m) = w916766 x y G n w u ^ m := by
  rw [w916766, w916766, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [w523590 k K] in
theorem w204041 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : w916766 x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • w916766 x y G n w (u a) := by
  simp only [w916766, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [w523590 k K] in
theorem w309741.w174153 {x y : K} {G : k[X][Y]} (h : w309741 x y G) (hx : w903725 k x)
    (n w : ℕ) (u u' : k[X][Y]) : w916766 x y G n w u = w916766 x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.w417036.2 hx
  rw [w916766, w916766, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.w316870]

end w439130.w250134
