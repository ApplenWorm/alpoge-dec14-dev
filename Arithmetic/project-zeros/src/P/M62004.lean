module
public import P.M26065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w525564
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem w757821 {τ' e : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp w107740 : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v922859 sc τ' y yp e) (heq : ∀ P E, w369767 E → yp P E = w107740 P E) : v922859 sc τ' y w107740 e :=
  fun X hX => v052466.w953472.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem w384241 {τ' e : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp w107740 : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v922859 sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, w107740 P = yp P) : v922859 sc τ' y w107740 e :=
  fun X hX => v052466.w953472.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem w770950 {τ' e e' : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v922859 sc τ' y yp e) (he : e ≤ e') : v922859 sc τ' y yp e' :=
  fun X hX => v052466.w953472.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem w439426 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg w404670.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add w404670]
        ring_nf

theorem w480742 {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : w648824.v670591 sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have w423507 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold w648824.v670591
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le]
        push_cast
        ring_nf

theorem w558721 (hT : w648824.w841544 sc) :
    10 * w648824.v670591 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ∧
      1 / sc.T ≤ 10 * w648824.v670591 sc 5 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) sc.w487912
  have h1 := w439426 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := w439426 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  rw [Real.rpow_neg w404670.le, Real.rpow_one] at h5
  have w095809 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold w648824.v670591
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem w780518 (hT : w648824.w841544 sc) {Z x : ℝ} {r : ℕ} (w272961 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (w449104 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (w859824 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (w648824.v670591 sc 1 * x)) ≤ w648824.v670591 sc 6 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w019127 : 0 ≤ Z := hr0.trans w449104
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ w019127 w272961 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast w404670.le]; norm_num
  have w037412 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold w648824.v670591; norm_num
  have w257099 : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add w404670]
    norm_num
  have hfin := w439426 (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul w449104 w859824 hx0 w019127
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (w648824.v670591 sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [w037412]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [w257099]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = w648824.v670591 sc 6 := rfl

theorem w341220 {c : ℕ} {g : w566519} (hW : w386538 c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, w491383, w874779, -, -, -, -, -⟩ := hW
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w813904).trans hG
  have w339800 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w865228 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right w339800 g.w890138.le)).trans w491383
  have w460873 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ w857782 hc).trans w874779
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) w603626
  have w414016 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w879478 w404670.le
  have w070453 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have w482701 : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w865228 (by linarith)
    have w860464 := (pow_le_pow_right₀ w813904 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at w860464
    rw [hϖ]
    linarith
  refine ⟨w070453, w482701, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right w482701 (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have w626430 : 1 ≤ sc.G ^ 3 := one_le_pow₀ w417284
  have w005050 : (100 : ℝ) ≤ sc.G := le_trans w879478 sc.w935568
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right w005050 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem w204187 {c : ℕ} {g : w566519} (hW : w386538 c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, w874779, w691213, -, hlo, w223238, -⟩ := hW
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w971392 := pow_le_pow_right₀ w813904 hc
  rw [pow_one] at w971392
  have w231552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le w195375
  have w759640 : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (w223238 P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact w759640
    exact_mod_cast this
  omega

theorem w427676 {Θ : ℝ} (w715732 : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have w573381 : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add w423507, Real.rpow_neg w423507.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have w212805 : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w715732 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [w573381]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 w212805) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end w920300.v359527.w525564
