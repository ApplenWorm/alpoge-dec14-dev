module
public import P.M75994
public import P.M46026
public import P.M55214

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

private lemma w242816 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b)
    (hc : w849085 n c) : w849085 n (a + b + c) := by
  obtain ⟨w845128, ⟨w672824, w674354⟩, w015032, w276667⟩ := ha
  obtain ⟨w841755, ⟨w808137, w287275⟩, w271599, w965372⟩ := hb
  obtain ⟨w871141, ⟨w708367, hBc⟩, w685942, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨w672824 + w808137 + w708367, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((w845128 m).add (w841755 m)).add (w871141 m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (w674354 m μ) (w287275 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (w015032 m μ) (w271599 m μ)) (w685942 m μ)
  · simp [w276667 m hm, w965372 m hm, zc m hm]

theorem w178017.v753664.w308518 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (w604799 : w.w323743 ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, w849085 n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (w028606 : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (w567686 : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.v753664 ω S n a₁ β q B₁ e₁) (h₂ : w.v753664 ω S n a₂ β q B₂ e₂) (h₃ : w.v753664 ω S n a₃ β q B₃ e₃) :
    w.v753664 ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases w713276 : Nonempty σ
  · obtain ⟨α₀⟩ := w713276
    have w110546 : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w110546
    have w463900 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, w158248⟩ := w604799 α₀
      have w094685 : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have w308160 : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg w094685
      have w226118 : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have w134757 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.w899016 P hP
      have w094430 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have w773064 : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := w158248 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) w773064
        _ ≤ S := w226118
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have w932398 := hst a₁ (by simp)
    have w174372 := hst a₂ (by simp)
    have w258021 := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : w263960 ω S n a₁ := ⟨fun P hP => ⟨w932398 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, w463900⟩
    have hS₂ : w263960 ω S n a₂ := ⟨fun P hP => ⟨w174372 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, w463900⟩
    have w716014 : w263960 ω S n a₃ := ⟨fun P hP => ⟨w258021 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, w463900⟩
    have w961691 : w263960 ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => w242816 (w932398 P hP α) (w174372 P hP α) (w258021 P hP α), hle P⟩, hcard, w463900⟩
    have w666939 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have w734527 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have w215014 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have w938736 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := w178017.v753664.v078602 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [w666939]; exact w961691) w604799 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [w734527]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [w666939, w734527, w215014] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have w562577 := w178017.v753664.v551651 hreg w961691 hσ w604799 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have w990265 : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [w990265] at w562577
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (w562577 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at w713276
    intro X hX
    have w933890 : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.w463243 ω S n b (fun α o => w136914 (w.v072991 β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, w029106, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (w029106 P)) hfe
    have h2 := w933890 (h₂ X hX)
    have h3 := w933890 (h₃ X hX)
    have w990265 : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [w990265]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end w883580.Field.v690086
