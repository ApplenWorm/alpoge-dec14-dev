module
public import P.M59858
public import P.M27901
import P.M99299
import P.M88122
import P.M07387
import P.M11041
import P.M96899

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w075803.w275980
theorem w734311 {A : v746865} {d : v622112 A} {C : ℝ} (hG : d.w002778 C) {k : ℕ} (hk : 2 ≤ k)
    (E : v746865.w494126 A k) (off : E.w932892 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.w932892 (v385319 (ℓ, 1)) → A.w152852 z' → w904492.w327685 z' ρ →
      w903466.w225675 (E.v892529 (v385319 (0, 1))).w219048 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))) * w903466.w225675 (E.v892529 (v385319 (0, 1))).w219048 -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.v892529 (v385319 (ℓ, 1))) ((A.pl ℓ).v885041 z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [v385319] using hoff) hz hρ
  have hct := w904492.w130284 A.mass E.tov999155 hk 1 (by simp) (by simpa [v385319] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := w560912.w473092 (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1)))
  rw [w560912.w500733] at hd
  simp only [padicValInt_self, v385319, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (w903466.w603083 (E.v892529 (0, 1)).w219048)]

variable {R : w913560} {S : v232698 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.w556291 Z α γ w k N a)

theorem w114461 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).w932892 (v385319 (s, 1)) := by
  refine ⟨by simp [v385319], fun v h => hs v ?_⟩
  simp [w904492.v999155.v957874, (F.E i).cast, F.w858857, v385319, w837720] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem w344771 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).w492462 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).w492462) ≤ R.J i ^ 4 := by
  have w513829 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (w913560.w508728 (R := R))
  have rr := v351515 (((w352097.w235287 (fun _ => by positivity)
    ((w352097.w503979 S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine w015675 ((IsBigO.fun_sum fun v _ => (w182507 ?_).trans w513829).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.v481252 (F.g v)).1.1
  filter_upwards [rr, w352097.w388164 R] with i hr w513829
  have e : ((F.E i).w492462 : ℝ) ≤ R.J i := by simpa [w904492.v999155.w492462, F.range] using hr
  have w702372 := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).w492462); push_cast at w702372
  have l1 : Real.log (2 * (F.E i).H * (F.E i).w492462) ≤ 2 * F.H * R.J i := by
    rw [F.w634693]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg w702372, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 w702372 (by positivity)]

theorem w852436 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.v208099 y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).v892529 (v385319 (0, 1))) :
    R.w597018 fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (P i, 1))) →
      w225675 x₀ ^ 2 / k - dist (S.v311397 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * w225675 x₀ ≤
        (S.v485645 (.fin P)).w427330 x ((S.v485645 (.fin P)).ν (S.v311397 a (S.K Z w))) := by
  choose τ w551961 w925897 w843468 using fun i => w734311 S.hA.w161648 hk (F.E i)
    (by simpa [v385319] using w114461 F (fun v => (hN v).ne') i)
  have small := R.w077154 τ (.of_forall w551961) (by
    filter_upwards [w344771 F] with i hi s using (w925897 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, w305471, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have w733626 := hy₀.w795797.2.1
  have w833574 : Tendsto (fun i => dist (F.w882505 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.v311397 a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.w844922 hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (w305471 i)) (by simp))
    (tendsto_const_nhds.div_atTop (w352097.w838450 S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((w913560.w240990 small).v873474 w913560.w650190).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy w883883 => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := w551961 i (ℓ i); positivity) ?_
      (w576315 S 2)
    filter_upwards [hℓ, v351515 hρ, w352097.w388164 R] with i hi w298106 w513829
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [w551961 i (ℓ i), mul_le_mul w298106 hi.2 (w551961 i (ℓ i)) (by linarith)]
  have left := (((w733626.pow 2).div_const (k : ℝ)).sub (w833574.mul w733626)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (w711910 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, w883883, e₀] with i hi hyi he
  have := w843468 i (ℓ i) (F.w882505 i) (ρ i)
    (w114461 F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end w357961.w075803.w275980
