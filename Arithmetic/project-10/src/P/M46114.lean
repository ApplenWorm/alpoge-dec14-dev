module

public import P.M73236
public import P.M74502
public import P.M42804

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

theorem w492833 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem w731748 (q : ℕ) (I : Finset v642603) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (w738688 q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace w913560
variable {R : w913560}
theorem w141350 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, w508728.eventually_ge_atTop 4] with i h w507425
  have w585370 : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [w551011 w507425 w585370 (by norm_num : 10 < 11), one_le_pow₀ (n := 10) w585370]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [w551011 w507425 w585370 (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) w585370]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg w585370)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem w648824.w731748 {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {E} (h : R.w648824 Z E) :
    ∃ I : ℕ → Finset v642603, ∀ᶠ p in R.w113581, DependsOn (fun ω α => E p α ω) (I p.1 : Set v642603) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.w247121 i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.w450365] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → w453644} {z : Fin 2 → ℕ → ℝ}
theorem v490046.w704199 (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.v322820 (Z 0 + Z 1) (z 0) := by
  have below : R.w098372 (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (w512847.w905906 1).v746011
    filter_upwards [hz, w508728.eventually_ge_atTop 1] with i hz w585370
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg w585370])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (w682678.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top w682678 _)
  exact (w189246 w512847 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.w905906 0

def w382262 (Z : Fin 2 → w453644) : Fin 3 → w453644 := ![Z 0, Z 0 + Z 1, Z 1]
theorem v490046.w288693 (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.v322820 (w382262 Z v) y := by
  fin_cases v
  exacts [⟨_, w512847.w905906 0⟩, ⟨_, w512847.w704199 hz⟩, ⟨_, w512847.w905906 1⟩]
theorem w648824.w382262 {E} (h : R.w648824 Z E) (v : Fin 3) :
    R.w648824 (fun _ : Unit => w382262 Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.w381272 (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (w058786 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, w913560.w382262]
  · exact h.comp (e 1)
end w913560

namespace v232698
variable {R : w913560} (S : v232698 R) {Z : Fin 2 → w453644} {z : Fin 2 → ℕ → ℝ}
def v930430 (Z : Fin 2 → w453644) (v : Fin 3) : S.X := S.K (fun _ : Unit => w913560.w382262 Z v) fun p => top R.n 1 p.2
theorem w894752 (w512847 : R.v490046 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.w648824 Z E) (v : Fin 3) :
    S.w623087 (fun p => S.A.w420401 p.2 (S.rep (S.v930430 Z v) p.1)) fun p => w954871 (S.ζ p) (E p) v :=
  (w667377 (S.w851747 _)).w305471 (S.w884959 (fun _ => w512847.w288693 hz v) (hE.w382262 v) _)
end v232698

end w357961.w075803
