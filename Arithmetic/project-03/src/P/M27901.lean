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
  filter_upwards [hC, w913560.w508728.eventually_ge_atTop C, w352097.w388164 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem v351515 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have w641148 := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (w913560.w508728 (R := R))).eventually_ge_atTop C
  filter_upwards [hC, w641148, w352097.w388164 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem w427555 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.w084376, w352097.w388164 R] with i hi w513829
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem w182507 {y} (h : S.w668408 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [w427555 S, w352097.w388164 R] with i hi w513829
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem w576315 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (w352097.w838450 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem w645075 (hP : (v921748.fin P).v364617 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.v208099 y x.1) {n}
    (hn : S.w768461 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.v485645 (.fin P)).w427330 x (S.v749107 P n))) := by
  refine ((S.w797018 hP).w949475 x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, v232698.w300530, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem w711910 (hP : (v921748.fin P).v364617 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.v208099 y x.1)
    (hy' : S.v208099 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).v885041 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.v485645 (.fin P)).w427330 x ((S.v485645 (.fin P)).ν z))) := by
  obtain ⟨w236842, e⟩ := (S.w797018 hP).w284144 z y' hy'
  rw [e]
  refine (w645075 hP hℓ hy w236842).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem w195264 (x z : S.X) : R.w597018 fun P => S.v319415.w760516 (.fin P) x z := by
  have hy := S.w851747 x
  have hy' := S.w851747 z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', w318804, w694965⟩ := hy'.1.range
  have both : ∀ i, w904492.w327685 (S.rep x i) (ρ i + ρ' i + 1) ∧ w904492.w327685 (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (w318804 i).mono (by omega)⟩
  have small := v232698.w068444 (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [v351515 ((hρ.add w694965).add (w352097.w952201 R 1)), w015675 (w182507 hy.1),
      w015675 (w182507 hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((w913560.w240990 small).v873474 w913560.w650190).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.w797018 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((w645075 hP eq hy hn).add (w645075 hP eq hy' hn)).sub (w576315 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (w645075 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, w352097.w388164 R] with i hi w513829
  have col := S.d.w456809 one_pos (hy.1.fin i) (hy'.1.fin i) (w438137.2 (both i).1)
    (w438137.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ w513829) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem w012005 {σ : Type} [Fintype σ] {Z : σ → w453644} (w512847 : w678855.w889322 R Z) :
    R.w597018 fun P => S.v319415.v599355 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have w979313 := w913560.w597018.v142819 count fun a _ => w913560.w597018.v142819 count fun b _ =>
    w195264 (S.K Z a) (S.K Z b)
  exact (w979313.v873474 w913560.w650190).mono fun P ⟨h, hP⟩ =>
    S.v319415.w058152 hP w512847 (S.v319415.w315813 hP w512847 dense h)

end w275980
end w357961.w075803
