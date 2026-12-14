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
  by_cases hx : 0 < x
  · have h1 : 0 < ⌈x / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := Nat.le_ceil (x / 2)
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x / 2)
    refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨1, odd_one, fun h => absurd h hx⟩

theorem w731748 (q : ℕ) (I : Finset v642603) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (w738688 q l₁ l₂) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ I, (a : ℕ × ℕ).2 < M :=
    ⟨I.sup (fun a => (a : ℕ × ℕ).2) + 1, fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a : ℕ × ℕ).2) ha)⟩
  refine ⟨M, M + 1, by omega, ?_⟩
  simp only [w738688, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun h => absurd (hM _ h) (by simp [w080701.v558972]),
    fun h => absurd (hM _ h) (by simp [w080701.v558972])⟩

namespace w913560
variable {R : w913560}
theorem w141350 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, w508728.eventually_ge_atTop 4] with i hq w513829
  have ht : 1 ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  have hc : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
  have hP : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    rw [show R.J i ^ 11 = R.J i * R.J i ^ 10 by ring]
    nlinarith
  have hA : 1 ≤ R.J i ^ (11 * R.n + 1) := one_le_pow₀ (by linarith)
  have hq' : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have := pow_le_pow_left₀ (by positivity) hP R.n
    rw [← pow_mul] at this
    rw [pow_succ, pow_succ] at *
    nlinarith
  rcases (q i).eq_zero_or_pos with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · calc Real.log (q i) ≤ Real.log (R.J i ^ (11 * R.n + 2)) := Real.log_le_log (by exact_mod_cast h0) hq'
      _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem w648824.w731748 {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {E} (h : R.w648824 Z E) :
    ∃ I : ℕ → Finset v642603, ∀ᶠ p in R.w113581, DependsOn (fun ω α => E p α ω) (I p.1 : Set v642603) := by
  classical
  let I₀ : ℕ × Nat.Primes → Finset v642603 := fun p =>
    if hp : Loc (fun ω α => E p α ω) then hp.choose else ∅
  refine ⟨fun i => (R.w247121 i).biUnion fun P => if hP : P.Prime then I₀ (i, ⟨P, hP⟩) else ∅, ?_⟩
  filter_upwards [h.1, tendsto_comap.eventually R.w450365] with p hp hw
  have hl : Loc (fun ω α => E p α ω) := hp.1
  refine (hl.choose_spec).mono ?_
  intro a ha
  refine Finset.mem_biUnion.2 ⟨p.2, hw, ?_⟩
  simp only [show (p.2 : ℕ).Prime from p.2.2, ↓reduceDIte]
  change a ∈ I₀ p
  simpa only [I₀, hl, ↓reduceDIte, Finset.mem_coe] using ha

variable {Z : Fin 2 → w453644} {z : Fin 2 → ℕ → ℝ}
theorem v490046.w704199 (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.v322820 (Z 0 + Z 1) (z 0) := by
  have hb : R.w098372 (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine w045432.mono' (w512847.w905906 1).v746011 (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hz, w508728.eventually_ge_atTop 1] with i hi w513829
    refine measureReal_mono (fun ω (hω : _ < _) => show _ < _ from lt_of_le_of_lt ?_ hω)
    have hl : 0 ≤ Real.log (R.J i) := Real.log_nonneg w513829
    rw [one_mul, le_div_iff₀ (by linarith), ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := (w189246 w512847 0 (fun _ v => v 1) (fun _ x y hxy => hxy 1 (by simp)) ⟨1, hb⟩).1.w905906 0
  simp only [Function.update_self] at this
  exact this

def w382262 (Z : Fin 2 → w453644) : Fin 3 → w453644 := ![Z 0, Z 0 + Z 1, Z 1]
theorem v490046.w288693 (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.v322820 (w382262 Z v) y := by
  fin_cases v
  exacts [⟨_, w512847.w905906 0⟩, ⟨_, w512847.w704199 hz⟩, ⟨_, w512847.w905906 1⟩]
theorem w648824.w382262 {E} (h : R.w648824 Z E) (v : Fin 3) :
    R.w648824 (fun _ : Unit => w382262 Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let L : ∀ m : ℕ, (Fin 2 → ZMod m) →+ (Unit → ZMod m) := fun m =>
    AddMonoidHom.mk' (fun x _ => ![x 0, x 0 + x 1, x 1] v) fun x y => by
      funext; fin_cases v <;> simp [add_add_add_comm]
  have hL : ∀ m, Function.Surjective (L m) := fun m y => by
    fin_cases v
    exacts [⟨![y (), 0], by funext; simp [L]⟩, ⟨![y (), 0], by funext; simp [L]⟩, ⟨![0, y ()], by funext; simp [L]⟩]
  refine ⟨h.1.mono fun p hp => ?_, (isBigO_of_le _ fun p => ?_).trans h.2⟩
  · convert hp.comp (w080701.w904530 (L _) (hL _)) using 1
    funext ω u; fin_cases v <;> rfl
  · unfold w080701.v780494
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨_, hu⟩ := hω
    apply hu
    fin_cases v <;> simp [w913560.w382262, hc]
end w913560

namespace v232698
variable {R : w913560} (S : v232698 R) {Z : Fin 2 → w453644} {z : Fin 2 → ℕ → ℝ}
def v930430 (Z : Fin 2 → w453644) (v : Fin 3) : S.X := S.K (fun _ : Unit => w913560.w382262 Z v) fun p => top R.n 1 p.2
theorem w894752 (w512847 : R.v490046 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.w648824 Z E) (v : Fin 3) :
    S.w623087 (fun p => S.A.w420401 p.2 (S.rep (S.v930430 Z v) p.1)) fun p => w954871 (S.ζ p) (E p) v :=
  v035323.w305471 (w667377 (S.w851747 _)) (S.w884959 (fun _ => w512847.w288693 hz v) (hE.w382262 v) _)
end v232698

end w357961.w075803
