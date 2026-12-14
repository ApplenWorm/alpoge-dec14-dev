module

public import P.M57271
public import P.M68519
public import P.M23841
public import P.M67794
public import P.M23283
public import P.M55214
public import P.M42796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w394665
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w217617

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) : w849085 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hanti m μ) (by positivity)
  · simp [hz m hm']

theorem w087229 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {S : ℝ}
    {n : ℕ} (hS : 100 ≤ S) {q Q : ℕ} [NeZero q] (w071167 : q ≤ Q) (w619423 : w524132 ω S n q)
    (w463900 : (Fintype.card w.D : ℝ) * Real.log Q ≤ S) (σ : Type) [Fintype σ] [DecidableEq σ] :
    w.w323743 ω S n (fun _ : σ => q) ∧ w.w323743 ω S n (fun _ : σ => Q) := by
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w772288 : (q : ℝ) ≤ Q := by exact_mod_cast w071167
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w739633 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h1 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
    have h2 : (4 : ℝ) ≤ S ^ 60 := by
      have : (100 : ℝ) ≤ S ^ 60 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : S ^ 80 = S ^ 20 * S ^ 60 := by ring
    rw [this]
    nlinarith [pow_nonneg hS0 20]
  have hP : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := fun P hP => by
    have hb := w619423 P hP
    have w773064 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    calc 4 * (P : ℝ) ^ n * S ^ 20 = (P : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left w739633 w773064
      _ ≤ q := by exact_mod_cast hb
  have hlq : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log w190203 w772288) hd) w463900
  exact ⟨fun _ => ⟨hlq, hP⟩, fun _ => ⟨w463900, fun P hP' => (hP P hP').trans w772288⟩⟩

end w217617

set_option maxHeartbeats 800000

open Classical in
theorem v651521 {w : w178017 L} {sc : w816080} {S G : ℝ} (hreg : w.w913560 sc.ω S G) (w916902 : w.w809109 ≤ sc.T)
    (hST : S ≤ sc.T) (w110354 : sc.e ≤ S⁻¹ ^ 14) (w568438 : sc.τ ≤ v918804 S) {N k M r g : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (w044020 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4))
    (hcard : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S)
    (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (w054873 : w875043 sc.ω sc.n k f β₀ h η)
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (w357697 : c₀ ≤ 1) (w457510 : (c₀ : ℝ)⁻¹ ≤ S)
    {q : ℕ} [NeZero q] [NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g))] (w619423 : w524132 sc.ω S sc.n q)
    (w463900 : (Fintype.card w.D : ℝ) * Real.log (q * ⌈S ^ 20⌉₊ ^ (2 * g)) ≤ S)
    {B e : ℝ} (he₀ : 0 ≤ e) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1) (hB : B + g * S ^ 46 ≤ G)
    (hB' : (2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) ≤ G) (τ : L ≃ₐ[ℚ] L)
    (hL : w996518 w sc.ω S sc.n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • w599257 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) B e)
    {σ : Type} [Fintype σ] [DecidableEq σ] (w105730 : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g) ≃ σ)
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ ν, w.w464112 sc q (a ν)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), w883580.Cone.w521941 (P : ℕ) sc.n
        (slice (2 ^ g) (64 * k) (w599257 (n := k) f h η r h (w105730.symm i.1).1.1
          (if i.2 = τ then (w105730.symm i.1).1.2 else Fin.rev (w105730.symm i.1).1.2)) (w105730.symm i.1).2)
        (a i.1 i.2) ≤ ρ ^ 2) :
    ∀ X : ∀ ν, w131897 → w778835 w.D q, w369767 (fun o ν => X ν o) →
      w.v090508 (w.w551967 J X) (S ^ 3 / c₀) ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) / c₀)
        (3 * ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) / c₀ + ρ + 1) := by
  classical
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w423507 : (0 : ℝ) < 64 * k := by linarith
  have w970366 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w724696 : Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) = N * k * M * (r + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have w220706 : Fintype.card σ = N * k * M * (r + 1) * 2 ^ g := by
    rw [← Fintype.card_congr w105730, Fintype.card_prod, w724696, Fintype.card_fin]
  have hg1 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have w825365 : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hK0 (by linarith)) hcard
  have w998693 : Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, w724696]
    calc N * k * M * (r + 1) * Fintype.card (L ≃ₐ[ℚ] L) =
        N * k * M * (r + 1) * 1 * Fintype.card (L ≃ₐ[ℚ] L) := by ring
      _ ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
        gcongr
        exact Nat.one_le_two_pow
  have w558066 : Fintype.card (σ × (L ≃ₐ[ℚ] L)) = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, w220706]
  have w902422 : Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) =
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, Fintype.card_prod, w724696, Fintype.card_fin]
  have w527485 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S :=
    le_trans (by exact_mod_cast w998693) w825365
  have w413779 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by rw [w558066]; exact w825365
  have w984382 : (Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [w902422]; exact w825365
  have w496416 : (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤ S := by
    have h1 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤
        ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by exact_mod_cast w998693
    have h2 : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
    calc (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L))
        ≤ 2 ^ (g + 1) * ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) := by ring
      _ ≤ S := hcard
  have w302204 : 64 * (k : ℝ) ≤ S := by
    have hpos : 1 ≤ N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hM) (pow_pos (by norm_num) g)) w970366
    have w370123 : k * (r + 1) ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
      calc k * (r + 1) = k * (r + 1) * 1 := by ring
        _ ≤ k * (r + 1) * (N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L)) := Nat.mul_le_mul_left _ hpos
        _ = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by ring
    have w393272 : ((k * (r + 1) : ℕ) : ℝ) * 2 ≤ S := by
      have : ((k * (r + 1) : ℕ) : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
        exact_mod_cast w370123
      nlinarith
    rw [hr] at w393272
    push_cast at w393272
    nlinarith
  have w071167 : q ≤ q * ⌈S ^ 20⌉₊ ^ (2 * g) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.ceil_pos.2 (pow_pos hS0 20)))
  have w406896 : (Fintype.card w.D : ℝ) * Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) ≤ S := by
    push_cast
    exact w463900
  have w604799 := (w217617.w087229 (w := w) (ω := sc.ω) (n := sc.n) w088852 w071167 w619423 w406896
    (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g))).1
  have w716695 := (w217617.w087229 (w := w) (ω := sc.ω) (n := sc.n) w088852 w071167 w619423 w406896
    ((Fin N × Fin k × Fin M) × Fin (r + 1))).2
  have w116214 := (w217617.w087229 (w := w) (ω := sc.ω) (n := sc.n) w088852 w071167 w619423 w406896 σ).1
  have w998374 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := fun P hP => by
    have hb := w619423 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w864776 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
    have w773064 : (P : ℝ) ^ sc.n ≤ q := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
      calc (P : ℝ) ^ sc.n ≤ (P : ℝ) ^ sc.n * S ^ 80 := le_mul_of_one_le_right this w864776
        _ ≤ q := by exact_mod_cast hb
    have hl : (sc.n : ℝ) * Real.log P ≤ Real.log q := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) w773064
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg w094685
    have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
    have w877104 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log w190203 (by exact_mod_cast w071167)) (Nat.cast_nonneg _)) w406896
    nlinarith
  let A : Nat.Primes → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ ν => w599257 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)
  have hAst : ∀ P ∈ sc.ω.S, ∀ i, w849085 sc.n (A P i) ∧ ∀ m μ, (A P i m μ : ℝ) ≤ 51 * k :=
    fun P hP i => w274764.w439872 w.w012600 w054873 hk hr hP i.1.1 _
  have w001722 : w263960 sc.ω S sc.n A :=
    ⟨fun P hP => ⟨fun i => (hAst P hP i).1, fun i m μ => ((hAst P hP i).2 m μ).trans (by linarith)⟩,
      w527485, w998374⟩
  have w140042 : ∀ P ∈ sc.ω.S, ∀ i m μ, (A P i m μ : ℝ) ≤ 64 * k :=
    fun P hP i m μ => ((hAst P hP i).2 m μ).trans (by linarith)
  have w398638 : ∀ _α : (Fin N × Fin k × Fin M) × Fin (r + 1), ∀ P ∈ sc.ω.S,
      (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ q := fun _ P hP => by
    have hb := w619423 P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have w912229 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
    have w195795 : (1 : ℝ) ≤ (P : ℝ) ^ sc.n := one_le_pow₀ hP1
    have w864776 : S ^ 80 ≤ (q : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) w195795) hb
    have w237059 : S ≤ S ^ 80 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hq' : (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by exact_mod_cast w071167
    have w354342 : Real.exp 1 ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have w502370 : 1 ≤ Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) w354342
    have w643909 : (Fintype.card w.D : ℝ) ≤ S :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w502370) w406896
    calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ S * (P : ℝ) ^ sc.n * S ^ 20 := by gcongr
      _ = (P : ℝ) ^ sc.n * S ^ 21 := by ring
      _ ≤ (P : ℝ) ^ sc.n * S ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) w912229
      _ ≤ q := hb
  have w147088 := w920300.v493898.w996518.w532650 (Θ := 64 * (k : ℝ)) (n := sc.n) (g := g) hreg w044020 (by linarith) w302204
    (σ := (Fin N × Fin k × Fin M) × Fin (r + 1)) w496416 (q := fun _ => q)
    (q₁ := fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) (fun _ => rfl) w604799 w716695 w398638 (a := A) w001722 w140042 hc₀ w357697 hB he hL
  let s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i =>
    slice (2 ^ g) (64 * k) (A P ((w105730.symm i.1).1, i.2)) (w105730.symm i.1).2
  have hs : w263960 sc.ω S sc.n s :=
    ⟨fun P hP => ⟨fun i => (w274764.w733245 (hAst P hP ((w105730.symm i.1).1, i.2)).1 (2 ^ g) w423507 _).1,
      fun i m μ => by
        have := (w274764.w733245 (hAst P hP ((w105730.symm i.1).1, i.2)).1 (2 ^ g) w423507 (w105730.symm i.1).2).2 m μ
        have h1 : ((s P i m μ : ℝ≥0) : ℝ) ≤ 1 := by simp only [s]; exact_mod_cast this
        linarith⟩, w413779, w998374⟩
  have w681963 : 0 ≤ (2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S :=
    add_nonneg (mul_nonneg (div_nonneg (by positivity) w423507.le) (add_nonneg he₀ (div_nonneg (by positivity) hS0.le)))
      (one_div_nonneg.2 hS0.le)
  have hM : w996518 w sc.ω S sc.n (fun P i => c₀ • s P i) (fun _ : σ => q)
      ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46)) ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) := by
    intro X hX
    have w640087 : w369767 (fun o α => X α o) := by convert hX
    let X' : ∀ i : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g), w131897 → w778835 w.D q := fun i => X (w105730 i)
    have hX' : w369767 fun o i => X' i o :=
      w357961.w080701.w063112.w523873 w640087 (Equiv.arrowCongr w105730.symm (Equiv.refl _))
    have h1 := w147088 X' (by convert hX')
    have hst : w263960 sc.ω S sc.n (fun P (i : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) ×
        (L ≃ₐ[ℚ] L)) m μ => c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2))) := by
      refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, w984382, w998374⟩
      · convert w217617.w491507 (w274764.w733245 (hAst P hP (i.1.1, i.2)).1 (2 ^ g) w423507 i.1.2).1 c₀
          using 1
        funext m μ
        simp only [slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have h2 : c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) ≤ 1 :=
          mul_le_one' w357697 (min_le_left _ _)
        have h3 : ((c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) : ℝ≥0) : ℝ)
            ≤ 1 := by exact_mod_cast h2
        linarith
    letI : DecidableEq (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) :=
      fun a b => Classical.propDecidable (a = b)
    have h2 := w178017.w463243.v182645 hst h1 (Equiv.prodCongr w105730 (Equiv.refl (L ≃ₐ[ℚ] L)))
    convert h2 using 1
    · funext P i
      obtain ⟨α, τ'⟩ := i
      funext m μ
      simp only [Function.comp, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Prod.map, id, s, slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · funext i o
      obtain ⟨α, τ'⟩ := i
      have hx : X (w105730 (w105730.symm α)) = X α := by rw [Equiv.apply_symm_apply]
      show τ' • w.w623945 1 (X α) o = τ' • w.w623945 1 (X (w105730 (w105730.symm α))) o
      rw [hx]
  exact w920300.v493898.w996518.exit hreg w916902 hST w110354 w568438 (σ := σ) (q := fun _ => q) w116214 J hc₀ w357697 w457510 w413779
    (s := s) hs hB' w681963 hρ hd hM

end w920300.v493898.w394665
