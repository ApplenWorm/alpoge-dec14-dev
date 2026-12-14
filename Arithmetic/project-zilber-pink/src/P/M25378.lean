module
public import P.M17457
public import P.M10891
public import P.M64423

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

def w531363 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def w364512 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem w897797 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    w271316 (1 : A) (-a) N * w531363 a N + w364512 a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, w271316, w531363, w364512, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem w899873 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    w781849 (a, 1) (N + 1) * w271316 (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, w271316, w781849, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem w048046 {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : v089970 W (w781849 (a, 1) (N + 1)) x = 0) : v089970 W (w364512 a N) x = 0 := by
  funext i
  rw [w830422, Pi.zero_apply]
  have h := congrFun hx ()
  rw [w830422, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [w364512, w781849, hi] using h
  · simp [w364512, hi]

theorem w110156 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    w837720 𝔽 (w781849 ((u, 1) : ℤ × ℤ) N) = w781849 ((u : 𝔽), 1) N := by
  ext _ i
  simp [w837720, w781849]

theorem w038242 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    w837720 𝔽 (w271316 (1 : ℤ) (-u) N) = w271316 (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [w837720, w271316, Matrix.map_apply]
  split_ifs <;> simp

theorem w514552 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (N : ℕ) :
    w322504.w553964 (𝔟.b (N + 1)) - w322504.w553964 (𝔟.b N) ≤ 𝔟.v857391 := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) := by
    intro m n hmn
    simp only [← w657597.w863589 𝔟 hp]
    exact w322504.w367611.monotone (w657597.w259485 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.w783979 N

theorem w350746 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) : w322504.w553964 (𝔟.b 0) ≤ 0 := by
  have h := w322504.w367611.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [w322504.w038050] at h
  simpa using h

theorem w490779 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (N : ℕ) :
    w322504.w553964 (𝔟.b N) ≤ N * 𝔟.v857391 := by
  induction N with
  | zero => simpa using w350746 𝔟
  | succ n ih =>
    have h := w514552 𝔟 n
    push_cast
    linarith

theorem w409052 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (h : 𝔟.w015542) (N : ℕ) :
    N * 𝔟.v857391 - 𝔟.v201174 ≤ w322504.w553964 (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.v857391 - w322504.w553964 (𝔟.b N) ≤ 𝔟.v201174 := le_ciSup h N
  linarith

theorem w981329 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).v663963 (w837720 𝔽 (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (w837720 𝔽 (w271316 (1 : ℤ) (-u) N)) := by
  rw [w110156, w038242]
  apply le_antisymm
  · rw [v747052.Sub.v186788]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).v663963 (w781849 ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← v747052.Sub.v105341]
      exact hx
    obtain ⟨hxS, w060408⟩ := Submodule.mem_inf.mp hx2
    have hxe := v747052.Sub.v205885.mp w060408
    rw [v747052.Sub.v254729, Submodule.mem_bot] at hxe
    have w577065 := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : v089970 M.W (w271316 (1 : 𝔽) (-(u : 𝔽)) N * w531363 (u : 𝔽) N + w364512 (u : 𝔽) N) x = x := by
      rw [w897797]
      simp
    rw [w515163, LinearMap.add_apply, w048046 _ _ x hxe, add_zero, ← w240270] at key
    refine v747052.Sub.v501117.mpr ⟨_, ?_, key⟩
    rw [← w577065]
    refine v747052.Sub.v205885.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [v747052.Sub.w122697, v747052.Sub.v915491, w899873, v747052.Sub.v306500]
    exact le_top

theorem w164083 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (w837720 𝔽 (w781849 ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.v892529 ((u : 𝔽), 1) := by
  rw [w110156]
  exact le_iSup (fun e => (𝔟.b e).map (w781849 ((u : 𝔽), 1) e)) N

theorem w069664 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (𝔟 : w657597 M) (h : 𝔟.w015542) :
    ∃ G : v897839 M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.v892529 ((u : 𝔽), 1)) ∧ G.rk = 𝔟.v857391 ∧ G.dg = 𝔟.v201174 :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.v892529 ((u : 𝔽), 1)
     rk := 𝔟.v857391
     dg := 𝔟.v201174
     w459166 := w490779 𝔟
     w649978 := w409052 𝔟 h
     w695860 := w514552 𝔟
     w882422 := w981329 𝔟
     w783725 := w164083 𝔟
     w453610 := fun _ => w657597.w453610 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem w465872 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (tov129527 t : Matrix κ ι O) : Matrix κ ι 𝔽) = w837720 𝔽 t := by
  ext i j
  simp [toF, tov129527, w837720]

theorem w974372 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : w322504.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : w883580.Field.v640539 𝔽 O M P 𝔓) :
    ∃ ib : w621864 M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.w199037 S = B.w199037 S := by
  refine ⟨{ w199037 := B.w199037, pure := B.w087250, bot := ?_, w530411 := B.w789482, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.w087250 (⊥ : M.Sub ι)
    rw [w322504.w629957] at h
    exact (v556251.v229830.v561332 v556251.w762388.1 h.1 bot_le (by rw [h.2, v556251.w762388.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.w373948 (tov129527 t) S S'
    rw [w465872, B.w798789, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.w536965 (tov129527 t) S
    rw [w465872, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end w883580.Field.w682013
