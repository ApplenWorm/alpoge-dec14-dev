module
public import P.M98476
public import P.M64671
import P.M06578
import P.M42796
import P.M51302
import P.M08896
import P.M09271
import P.M00188
import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w429198
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

theorem w256313 {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w814361 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have w251178 : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) he0
      _ = β := h1
  have w264636 : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ w857782
  have w053627 : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have w619322 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have w352159 : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have w809874 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ w857782 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right w053627 hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

theorem w117725 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : sc.T ^ c ≤ g.β := w080981.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := w080981.1.2.2.2.2.1
  have w991786 : 62 ≤ c := by omega
  have w619322 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ w857782 w991786).trans w236722
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w619322
  have w813904 : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨w619322, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := w813904
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem w278032 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    ∀ w760178 : w036615, w225675 (w760178.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * w501510 sc.n w696289.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, w530770 (D.z v) (w760178.v480196 w.W) := by
  intro w760178 w421561
  have h1 := w497680 hI w760178 w421561
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.w487912
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have w032394 := w256313 hT hk' (w117725 hc w080981).1
  nlinarith

open Classical in
theorem w064187 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.v565840.v892529 q).v463997| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [w904492.v999155.w818702 D hq]
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w814361 : 0 ≤ g.β := g.w751549.le
  have w573381 : ∀ v, |(D.z v).v463997| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists _ (hI.w833458 v) hε
    obtain ⟨E, hE⟩ := hI.w058702 P hP
    have hd := hQ E hE
    have w572634 : P ∈ w.w467740 := hI.hω hP
    have hm := (w.w986725 w572634 (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.w884369 P hP
      have h2 := (w117725 hc w080981).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have w400209 : w369767 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := w259887 (i := ((none : Option (σ₀ ⊕ σ₁)), w696289.τ)) (j := (some (.inr w696289.j), w696289.τ))
      (by simp) w400209 ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have w266278 := w178017.w335658 w.v886128 P h7 (fun α => hI.hb α) hU
    have hab := (w560912.w869930 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).v463997| = |(D.z v).v463997 - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ w266278
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))) w814361
  calc |∑ v, (D.z v).v463997| ≤ ∑ v, |(D.z v).v463997| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => w573381 v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end w883580.Field.v690086.w429198
