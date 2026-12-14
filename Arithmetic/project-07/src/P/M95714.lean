module
public import P.M63347
import P.M84051
import P.M78494
import P.M94976

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w480668
open w075803 w903466

theorem w948958 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : w075803.v296260 n κ a = w075803.v296260 n 1 a * κ := by
  simp only [w075803.v296260, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w883447 {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : w216828 ζ κ κ₁ l) {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w225675 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * v376252 σ n 1 x y * a y) * κ := by
  rw [← w206583, h.gram E a a hE]
  simp only [Finset.sum_mul, w024046.w156719 σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem w389780 {ζ ζ' : w745122 W n} {κ κ' e δ r : ℝ} {α γ : σ} (w713276 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (w305471 : ∀ E : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => E α ω) → w225675 (ζ E a) ≤ r)
    (h : w151421 ζ κ α γ a k e) :
    w151421 ζ' κ' α γ a k (e + (w075803.v296260 n 1 (fun j => a (α, j)) - w075803.v296260 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, w369767 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using w550942.w440379 hE w713276 isUnit_one (N v)
  have test := w550942.w440379 hE w713276 hβ χ
  have inj : Function.Injective fun v => w910115 (w342176 (N v)) := w550942.w001125.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (w305471 E hE)
  have hr : 0 ≤ r := (w603083 _).trans (size E hE)
  have w521622 : ∀ E : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => E α ω) → w225675 (ζ' E a) ≤ w225675 (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [w305471 E hE, show dist (ζ E a) 0 = w225675 (ζ E a) from rfl])
  obtain ⟨w994276, bound⟩ := w603710 W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (w910115 s)
  have w698679 := w994276.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (w305471 _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w698679 bound'
  set h := v568159 p (fun v => w910115 (w342176 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (w910115 s)
  set h' := v568159 p (fun v => w910115 (w342176 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (w910115 s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : w530770 h w - w530770 h w' ≤ k * r * δ := (w000746 h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ w305471 _ test) dist_nonneg (by positivity))
  have second : w530770 w' h - w530770 w' h' ≤ (r + δ) * (k * δ) := (w000746 w' h h').trans
    (mul_le_mul ((w521622 _ test).trans (by linarith [size _ test])) w698679 dist_nonneg (by positivity))
  have square : w225675 (ζ' E a) ^ 2 ≤ w225675 (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (w603083 _) (w521622 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [w044525 w' h, w044525 w' h'] at second
  rw [w948958 n κ, w948958 n κ] at main
  rw [w948958 n κ', w948958 n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : w913560} (S : v232698 R) {ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n}

abbrev w262819 (ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), w369767 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem w161928 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.w113581,
    ∀ E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n), (w369767 fun ω α => E α ω) → w225675 (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.w590038.comp R.w150986).const_mul g).eventually_le_const (lt_add_one _), S.w870895,
    w024046.w885716 (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← w883447 hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem w522722 {w374330 : ℕ → ℝ} (lim : Tendsto (fun i => w374330 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (w305471 : w262819 S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (w713276 : α ≠ γ) (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.w113581, w151421 (ζ p) (w374330 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := w161928 S a
  set t := ∑ q, (a q : ℝ)
  set m := w075803.v296260 R.n 1 (fun j => a (α, j)) - w075803.v296260 R.n 1 fun j => a (γ, j)
  have w364845 : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const w364845).and self_mem_nhdsWithin).exists
  have w630835 := ((S.w590038.sub lim).const_mul m).comp R.w150986
  rw [sub_self, mul_zero] at w630835
  filter_upwards [S.w305037 α γ a k _ w713276 ha w364845, w305471 x hx, size, w630835.eventually_le_const w364845, w024046.w885716 (S := S)]
    with p w570199 w305471 size w630835 pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (w389780 w713276 (fun E => w305471 E a) size w570199 E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at w630835
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem w952466 (w305471 : w262819 S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [w305471 ε hε, hE] with p w305471 hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (w305471 (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem w021872 (w305471 : w262819 S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (w952466 w305471 hE j))

end w357961.w560388.w480668
