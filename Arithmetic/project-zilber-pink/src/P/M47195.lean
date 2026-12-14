module
public import P.M00286
public import P.M08896
public import P.M49943
public import P.M93241

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w463243.v729508 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {V : σ → w131897 → ℤ} {B e : ℝ} (h : w.w463243 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → w131897 → ℤ) :
    w.w463243 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, f, hy, w029106, w596599, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hsa : ∀ x, w849085 n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact w797619 n
  have h0 : w.v896483 P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    w178017.w469567 w P h7 (w051669 Sum.inr_injective hE.1)
  rw [w178017.w333059 w P h7 hsa hE.1, h0, w360789]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨w051669 Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem w178017.w463243.w441007 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : w263960 ω S n a) (hb : w263960 ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.w521941 (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → w131897 → ℤ} {B e : ℝ}
    (h : w.w463243 ω S n a V B e) : w.w463243 ω S n b V B (e + r) := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (w029106 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.w654244, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    have hd := w178017.w908778 w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.v896483 P n (a P) E) (w.v896483 P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.v896483 P n (a P) E) (y := w.v896483 P n (b P) E)]
    calc dist (w.A.w420401 P y) (w.v896483 P n (b P) E)
        ≤ dist (w.A.w420401 P y) (w.v896483 P n (a P) E) + dist (w.v896483 P n (a P) E) (w.v896483 P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem w178017.w463243.v310850 {w : w178017} {ω : v052466} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S j a) {V : σ → w131897 → ℤ} {B e : ℝ}
    (h : w.w463243 ω S j a V B e) : w.w463243 ω S n a V B e := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  refine ⟨y, f, hy, w029106, w596599, fun P hP E hE => ?_⟩
  rw [w178017.w813023 w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.v040221 hjn)

theorem w178017.w463243.v388482 {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} (ht : w733139 ω S n a V) (hst : w263960 ω S j a) {B e : ℝ}
    (h : w.w463243 ω S n a V B e) : w.w463243 ω S j a V B (e + 1 / S) := by
  unfold w178017.w463243 w178017.w006080 at h ⊢
  obtain ⟨y, f, hy, w029106, w596599, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have w691372 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w943294 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have w965514 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (w029106 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.w654244, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, w683593, H, hH⟩ := htP P hP
    have w837062 := hH.v040221 (j := j) hjn
    have w835137 := hst.1 P hP
    have h1 : dist (w.A.w420401 P y) (w.v896483 P j (a P) (fun α o => v040221 (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w178017.w813023 w P hjn w835137.1 hH.1]
      exact hf P hP H hH
    have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
    have hτ1 : v918804 S ≤ S⁻¹ := by unfold v918804; exact pow_le_of_le_one w943294 w691372 (by norm_num)
    have w011886 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have w044308 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) w011886) w683593
    have w713276 : ∀ α, v780494 (fun o => v040221 (P : ℕ) j (H α o) ≠ E α o) ≤ v918804 S + v918804 S := fun α =>
      w239044.w652197 ⟨w264627 w837062.1 α, w837062.2 α⟩ ⟨w264627 hE.1 α, hE.2 α⟩
    have h2 := w178017.w016761 w P w835137.1 w835137.2 w837062.1 hE.1 (by linarith) (by linarith) w713276
    have w336326 : 0 ≤ w001460 (v918804 S + v918804 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := w265178 hS (by linarith) (by linarith : v918804 S + v918804 S ≤ 5 * v918804 S)
      (mul_nonneg (Nat.cast_nonneg _) w011886) w044308
    have h4 : 4 * S * (Fintype.card σ : ℝ) * w001460 (v918804 S + v918804 S) (j * Real.log P) ≤
        4 * S * S * w001460 (v918804 S + v918804 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) w336326
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one w943294 w691372 (by norm_num)
    calc dist (w.A.w420401 P y) (w.v896483 P j (a P) E)
        ≤ dist (w.A.w420401 P y) (w.v896483 P j (a P) (fun α o => v040221 (P : ℕ) j (H α o))) +
          dist (w.v896483 P j (a P) (fun α o => v040221 (P : ℕ) j (H α o))) (w.v896483 P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end w883580
