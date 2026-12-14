module

public import P.M95056
public import P.M09279
import P.M91265
import P.M11587

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {w914793 Wo w147319 w167489 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (w147319 v)] [∀ v, Fintype (w167489 v)]

theorem w417749.w545288 {S : (∀ v, w914793 v × Wo v) → ℚ} {T : (∀ v, w147319 v × w167489 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : w417749 S ord h) (hT : w417749 T ord h') : w417749 (w545288 S T) ord (h + h') :=
  w495053.w885657 hS hT

theorem w417749.w593968 {T : (∀ v, w914793 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : w417749 T ord h) (n : ℕ) :
    w417749 (w593968 n T) ord (n * h) :=
  w495053.w433074 hT n

theorem w191995 {T : (∀ v, w914793 v × Wo v) → ℚ} {ord : V → ℕ} (w472461 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (w914793 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : w417749 T ord h :=
  w495053.w191995 w472461 t ht hW hh

variable {T : (∀ v, w914793 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, w914793 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, w914793 v) × Fin R) → ℚ}

theorem w457192 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((w378154 T m R).w857491 ν).v038025 u θ) := fun x => by
  rw [w495053.w871900]
  simpa using w495053.w477492 (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.w857491 ν w) x

theorem w569031 {ord : V → ℕ} {h : ℝ} (hT : w417749 T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((w378154 T m R).w857491 ν).v038025 u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [w495053.w711981]
  refine (w495053.w383285 (hT.w593968 ν) (by positivity) _ hθ (fun _ => w495053.w100854) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem w674342 (F : Flat) (y : V → v297605) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, w914793 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (w156992 Y y) ≤ F.val (w156992 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : v810589 V m, Fin ν → w914793 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((w378154 T m R).w857491 ν).v038025 u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (w156992 a fun s => w510113 y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (w156992 T y) + Flat.w844658 y * Real.log 4 - κ * η) +
            (Flat.w844658 fun s : v810589 V m => w510113 y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have w756927 : T = Y + E := (add_sub_cancel Y T).symm
  have w012243 : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, w914793 v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨w495053.w817902 Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), w495053.w531987 _ hθ hY w012243 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (w495053.w717848 _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [w495053.w871900, show w857491 ν T = w857491 ν (Y + E) from congrArg _ w756927]
    refine w495053.w992783 _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.v881741 y) (Real.log_nonneg one_le_two)
    refine (w495053.w699605 _ F y (β := F.val (w156992 T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (w495053.w551209 F.tov412880 y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [w495053.w646672, w495053.w646672, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end w357961.v174784
