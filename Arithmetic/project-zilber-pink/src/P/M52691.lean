module
public import P.M78193
public import P.M70160
public import P.M50202
public import P.M46026
public import P.M55214
public import P.M62434
public import P.M73993

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w178017.v753664.w066359 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (w504046 : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (w577484 : w.w323743 ω S 13 (fun _ : Unit => Q)) (w146387 : w.w323743 ω S 1 (fun _ : Unit => Q))
    (hq : w.w323743 ω S 1 (fun _ : Unit => q)) (w720522 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (w985840 : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.v753664 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => w710744 g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have w938736 : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have w794512 : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have w754179 : 10 / S = 10 * u := by rw [hu]; ring
  have w620936 : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → w263960 ω S m (fun (_ : Nat.Primes) (_ : Unit) => w710744 f) :=
    fun m h1 h13 M f hf hM hfM w247499 => w394413 hf hM hfM w247499 h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (w504046 μ).trans (by norm_num)
  have w970513 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).v388482 hreg (by norm_num)
      (w990789 w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) w577484 hX) w970513
  have w387345 : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => w710744 g) =
      fun _ _ => w710744 (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, w710744]
    split_ifs <;> simp
  have w299283 : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have w719845 : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [w504046 μ]
  have w061237 := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) w299283 (by norm_num) w719845 (by linarith)
  have h2 := w178017.v753664.smul hreg w970513 (c := 16) (by push_cast; linarith) (by rw [w387345]; exact w061237) w146387
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [w387345] at h2
  have h3 := w178017.v753664.v551651 hreg w061237 (by simp; linarith) w146387 (fun _ => w720522) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have w562577 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (w710744 (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => w710744 fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [w710744]
    split_ifs <;> simp
  rw [w562577] at h3
  have w262958 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := w299283.min measurable_const
  have w623420 : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := w178017.v753664.v092244 hreg (hst 1 le_rfl (by norm_num) 1 _ w262958 zero_le_one w623420 (by linarith))
    (by simp; linarith) w146387 hq (fun _ => w985840) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem w242395 {w : w178017 L} {ω : v052466} {S w046264 : ℝ} {m Q : ℕ} (w916902 : w.w809109 ≤ w046264)
    (w147088 : 100 * w046264 ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : w883580.w323743 ω S m (fun _ : Unit => Q))
    (w119461 : Real.log Q ≤ 100 * w046264) : w.w323743 ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w877290 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w262360 : 0 ≤ w046264 := by linarith
  have w823810 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have w877074 := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ w046264 * (100 * w046264) :=
        mul_le_mul (hd.trans w916902) w119461 w823810 w262360
    _ ≤ S := by nlinarith [mul_le_mul w147088 w147088 (by positivity) w877074]

theorem w107639 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : w127755 L) : w932320 L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G w046264 l Y q _inst hreg w916902 hL2 w862524 w932139 hW hT w147088 w285604 _ _ w040100 w108215 hq w017274 => ?_⟩
  have w088852 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have w877074 := Real.sqrt_nonneg S
  have w098450 : 200 ≤ Real.sqrt S := by linarith
  have w397041 : 200 * Real.sqrt S ≤ S := by nlinarith
  have w224482 : 40000 ≤ S := by linarith
  have w262360 : 0 ≤ w046264 := by linarith
  have w683911 : 100 * w046264 ≤ S := by linarith
  have w994144 : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans w285604
  have w308160 : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.w654244]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have w094430 : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have w833300 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have w597482 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ w597482]
  have w116192 : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.w899016 P₀ hP₀
    linarith [w833300 P₀ hP₀]
  have w011886 : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ w046264 := fun P hP =>
    (Real.log_le_iff_le_exp (w094430 P)).mpr (hW P hP).2
  have w146394 : Real.log Y ≤ w046264 := by
    have w498202 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) w498202).trans (w011886 P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.w183439 ω Y (S ^ c)⁻¹ := w178017.w183439.mono w hinv hT
  obtain ⟨k, w630399, w860707, w794563⟩ := w611409 c w088852 w285604
  obtain ⟨Q, w307765, w604799, w720522, w985840, w119461⟩ :=
    w458255 (ω := ω) (q := q) w224482 hL2 w862524 w683911 w116192 w146394 w833300 w017274
  have : NeZero Q := ⟨w307765⟩
  have w660668 : ∀ m ≤ 13, w.w323743 ω S m (fun _ : Unit => Q) := fun m hm =>
    w242395 w916902 w147088 (by linarith) (w604799 m hm) w119461
  have w570158 : 8 * l ≤ l ^ 2 := by nlinarith
  have w746639 : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) w570158 c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := w108215
  have w726199 : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg w308160.le 3)]
    linarith
  have hsr := hc w ω β S G w046264 (100 * w046264) (8 * l) Y 13 4 1 k Q hreg w916902 hT' hL2 w862524 w932139 w146394
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) w860707 w794563 w746639 w726199
    (w660668 13 le_rfl) (by linarith) w119461 w147088
  obtain ⟨hgm, w504046, w721946⟩ := w174905 w630399 w308160
  have w907166 : v872073 (w063852 k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      w710744 fun μ => (max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact w549709 _ (by norm_num)
  obtain ⟨hKG, w539050⟩ := w756527 c w224482 hL2 w683911 w285604 w040100
  have h13 : w.v753664 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ =>
      (max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * w046264 ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [w907166] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have w631490 : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [w011886 P hP]
  have h4 := w178017.v753664.w066359 hreg w224482 hgm w504046 w631490 (w660668 13 le_rfl) (w660668 1 (by norm_num)) hq w720522
    w985840 (mul_nonneg w308160.le (pow_nonneg w262360 _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := w721946 μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono w539050 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end w883580.Field.v690086
