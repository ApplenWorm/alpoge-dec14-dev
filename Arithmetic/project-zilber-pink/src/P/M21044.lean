module
public import P.M25545
public import P.M25393

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)} {m : ℕ}

theorem w233227 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : w849085 n (w398937 j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w398937; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold w398937; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold w398937; funext μ; simp [show ¬ i < j by omega]

theorem w576585 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem w311214 {η l : ℝ} (h : w080701.w478944 p η l) (w054873 : w247121 η l ⊆ v383305 p) (L : w057328 D η l)
    (hm : m < n) {w : w131897 → ZMod (p ^ n)} (hw : w369767 w) :
    w255659 S n (w398937 (m + 1) ((lo η l).toNNReal • w609296 η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (v040221 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, w700477, w307406⟩ := w382690 w054873
  rw [w147298 S hmeas ⟨_, w700477⟩ hm hw, w530749 w307406, S.w501587 (w516697 w054873) _ hm hw]
  congr 1
  show S.Z (w609296 η l) (m + 1) (v040221 p (m + 1) ∘ w) = _
  rw [S.link η l h w054873 L (m + 1) _ (w551233.w185481 hm hw)]

theorem w785840 {η l : ℝ} (h : w080701.w478944 p η l) (w054873 : w247121 η l ⊆ v383305 p) (L : w057328 D η l)
    (hm : m < n) {w : w131897 → ZMod (p ^ n)} (hw : w369767 w) :
    w255659 S n (w398937 m ((lo η l).toNNReal • w609296 η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (v040221 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, w700477, w307406⟩ := w382690 w054873
  rw [w147298 S hmeas ⟨_, w700477⟩ hm.le hw, w530749 w307406, S.w501587 (w516697 w054873) _ hm.le hw]
  congr 1
  show S.Z (w609296 η l) m (v040221 p m ∘ w) = L.G m (v040221 p m ∘ (v040221 p (m + 1) ∘ w))
  rw [S.link η l h w054873 L m _ (w551233.w185481 hm.le hw)]
  congr 1
  funext ω
  exact (w619936 (Nat.le_succ m) hm _).symm

theorem w094958 {η l : ℝ} (h : w080701.w478944 p η l) (w054873 : w247121 η l ⊆ v383305 p) (L : w057328 D η l)
    (hm : m < n) {w : w131897 → ZMod (p ^ n)} (hw : w369767 w) (ε ε' : ℝ≥0) :
    w255659 S n (ε • w398937 m ((lo η l).toNNReal • w609296 η l) + ε' • w398937 (m + 1) ((lo η l).toNNReal • w609296 η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (v040221 p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (v040221 p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, w700477, -⟩ := w382690 w054873
  have hb := w233227 (n := n) hm.le hmeas w700477
  have hb' := w233227 (n := n) (j := m + 1) hm hmeas w700477
  rw [w890105 S (w576585 hb ε) (w576585 hb' ε') hw, w524991 S hb ε hw, w524991 S hb' ε' hw,
    w785840 S h w054873 L hm hw, w311214 S h w054873 L hm hw, w658576, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem w852406 {η l : ℝ} (h : w080701.w478944 p η l) (w054873 : w247121 η l ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (v812354 p N (w118096 S n m ((lo η l).toNNReal • w609296 η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • w609296 η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * v489123 η)) := by
  obtain ⟨L⟩ := w481693 (D := D) h
  obtain ⟨O, w831488, -, -⟩ := L.step m
  have w745764 : w369767 (v908891 (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂)) := w551233.w289219 hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.v596482; have := h.w173977
    nlinarith
  have w354342 : 2 * Real.exp (v489123 η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.w512593
    have h4 := h.w173977
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold v489123
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := w787681.Lift.w639286 h (L.good m) w745764 N w831488 (α := 1) le_rfl w354342 s
  have w058641 : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • v812354 p N (fun v => (lo η l).toNNReal •
        w501155 (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) v) s)
        (w501155 (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) s) ≤ η * √(2 * v489123 η) / N.card := key.2.2
  have w417284 : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [w903466.zero_smul']
  rw [w417284] at w058641
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le w316566] at w058641
  have w833458 : w118096 S n m ((lo η l).toNNReal • w609296 η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      w501155 (L.G (m + 1)) ((L.G m).up (m + 1)) (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) v := by
    funext v
    exact w024162 S h w054873 L hm hE v
  have hU := (w418397 (p := p) hE s).1
  have w007697 : w662844 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • w609296 η l) E₁ E₂ s =
      (lo η l).toNNReal • w501155 (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) s := by
    unfold w662844 w372404 w501155
    rw [w094958 S h w054873 L hm (w369767.v206528 hU), w094958 S h w054873 L hm (w369767.snd hU), ← w658576,
      w575147 hm, w057850]
  rw [w833458, w007697, smul_smul]
  set X := v812354 p N (fun v => (lo η l).toNNReal •
    w501155 (L.G (m + 1)) ((L.G m).up (m + 1)) (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, w903466.w889043]
  have w652731 : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have w306636 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * v489123 η) / N.card) :=
        mul_le_mul_of_nonneg_left w058641 c.coe_nonneg
    _ = lo η l * (η * √(2 * v489123 η)) := by
        rw [w652731, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ w306636.ne'
        linear_combination (lo η l * (η * √(2 * v489123 η))) * hinv

end w883580.Cone
