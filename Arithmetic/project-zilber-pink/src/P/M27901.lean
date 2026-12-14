module
public import P.M45997
public import P.M01521
public import P.M21092
import P.M11041
import P.M08528

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace w275980
variable {R : w913560} (S : v232698 R) {f : ℕ → ℝ}

theorem w015675 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.w513829.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi w513829
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans w513829)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans w513829) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem v351515 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have w641148 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.w513829.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, w352097.w388164 R, w641148] with i hi w513829 hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem w427555 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.w084376, w352097.w388164 R] with i hi w513829
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem w182507 {y} (h : S.w668408 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [w427555 S, w352097.w388164 R] with i hi w513829
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem w576315 (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (w352097.w838450 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem w645075 (hP : (v921748.fin P).v364617 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.v208099 y x.1) {n}
    (hn : S.w768461 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.v485645 (.fin P)).w427330 x (S.v749107 P n))) := by
  refine ((S.w797018 hP).w949475 x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have w463900 : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, v232698.w300530, Finset.sum_singleton]
  exact mul_div_mul_left _ _ w463900

theorem w711910 (hP : (v921748.fin P).v364617 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.v208099 y x.1)
    (hy' : S.v208099 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).v885041 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.v485645 (.fin P)).w427330 x ((S.v485645 (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.w797018 hP).w284144 z y' hy'
  rw [hν]
  refine (w645075 hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem w447613 {y y' : ℕ → S.A.M.F} (h : S.w668408 y) (h' : S.w668408 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ S.A.w152852 (y' i) ∧ w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, w501155, hρ⟩ := h.range
  obtain ⟨ρ', w980239, w694965⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [v351515 ((hρ.add w694965).add (w352097.w952201 R 1)),
    w015675 (w182507 h), w015675 (w182507 h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (w501155 i).mono (by omega), (w980239 i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem w195264 (x z : S.X) : R.w597018 fun P => S.v319415.w760516 (.fin P) x z := by
  have hy := S.w851747 x
  have hy' := S.w851747 z
  have w046396 := (v232698.v208099.box hy hy').1
  obtain ⟨ρ, hρ⟩ := w447613 hy.1 hy'.1
  refine ((w913560.w240990 (v232698.w068444 hρ)).v873474 w913560.w650190).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.w797018 hP).surj p
  have w305471 := hℓ.mono fun i hi => hi.1
  have lim := ((w645075 hP w305471 hy hn).add (w645075 hP w305471 hy' hn)).sub (w576315 S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (w645075 (x := x ⊞ z) hP w305471 w046396 hn) ?_
  filter_upwards [hℓ, hρ, w352097.w388164 R] with i hi hr w513829
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨w971534, w197121, ly, w821584, -⟩ := hr
  have key := S.d.w456809 one_pos w971534 w197121 (w438137.2 ly) (w438137.2 w821584) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ w513829) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem w012005 {σ : Type} [Fintype σ] {Z : σ → w453644} (w512847 : w678855.w889322 R Z) :
    R.w597018 fun P => S.v319415.v599355 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, w236722, w416322⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have w140197 : R.w597018 fun P => ∀ q ∈ T ×ˢ T, S.v319415.w760516 (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    w913560.w597018.v142819 (w236722.prod w236722) fun q _ => w195264 (S.K Z q.1) (S.K Z q.2)
  refine (w140197.v873474 w913560.w650190).mono fun P ⟨h, hP⟩ => ?_
  exact w678855.w058152 S.v319415 hP w512847
    (w678855.w315813 S.v319415 hP w512847 w416322 fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end w275980
end w357961.w075803
