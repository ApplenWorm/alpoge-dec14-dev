import P.M05927
import P.M89751
import P.M13088
import P.M48751
import P.M12412
import P.M51497

noncomputable section
namespace w439130.w335420
open w351061 MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.V.w121505 w439130.v875870
open w439130.v875870.w753611 w439130.w777336

namespace w714136

theorem w773996 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    v992012 g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem w707339 {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem w942416 (hF : w945843 a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : w854558 g z κ) (hφ : w854558 g z φ) (hh : w854558 g z h) (hj : w854558 g z j) (w018247 : φ ≠ 0)
    (hj0 : j ≠ 0) : w854558 (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (w707339 a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [w056610.w637777.w968506 h2 hκ, w056610.w637777.w968506 h2 hφ,
      w056610.w637777.w968506 h2 hh, w056610.w637777.w968506 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      w773996 _ _ (by omega),
      w773996 _ _ (by omega), ?_, ?_⟩
    · simp [w018247, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem w774265 (hF : w945843 a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : w854558 g z x)
    (hy : w854558 g z y) : w854558 (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (w707339 a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, w773996 _ _ hd, w002415 g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem w690857 (g : ℕ) :
    (w127987 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (v538031 g) := by
  have h := w260776.w324033 (f := w127987 (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => w260776.w559141 hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (w260776.w327556 (2 * g + 1))
  refine le_trans (by omega) (h.trans (w666759 ?_))
  unfold v538031
  nlinarith [Nat.zero_le g]

theorem w564911 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s)
    (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    w693344 w107538 u = (w300384 𝒜 w107538).w965591 u := by
  unfold w693344
  rw [← Matrix.det_transpose]
  rfl

end w714136

open w714136 in
theorem w947565 : w714136 := by
  intro w528673 w712974 w232560 w908336 g k _ _ V q s 𝒜 w107538 K φ κ i Y W c h j h𝒜 hU w197245 hK hφ hκ hYW hc hY hW w190862
  classical
  have hbound := w690857 g
  have t1 : w733139 (g + 1) (w127987 (g + 1)) := by
    have := w232560 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have w894856 := w908336 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound w894856
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have w802162 : IsTranscendenceBasis ℚ 𝒜.τ :=
    (w712974 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.w891976⟩
  have w614938 : w790775 (g + 1) (w300384 𝒜 w107538) (w247776 𝒜) :=
    ⟨w802162, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have w203289 : w945843 (g + 1) (w127987 (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ w802162 (by omega)
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have w336326 : κ ≠ 0 := w049252 hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := w528673 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ w107538 K φ κ Y W c h j hU
    (𝒜.w817967 i) w197245 hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O w791811 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have w417284 := t1.v707039 x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', w854558 (w127987 (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    w942416 w203289 (by omega) hκ.2 hφ (w190862 i').1 (w190862 l).2 w018247 hjl
  have w055743 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero w336326 (mul_ne_zero w018247 hjl))) (pow_ne_zero _ hi₀)
  have hLog : w911223 (w127987 (g + 1) x₀) (w300384 𝒜 w107538) (w247776 𝒜) c.den (𝒜.t i) b :=
    ⟨w413701 h𝒜 (by omega) w107538, w401419 𝒜 w107538 w197245, by omega,
      fun l' => w056610.w637777.w968506 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, w055743⟩,
      fun O' w494166 w868126 => hO l hjl O' w494166 w868126⟩
  obtain ⟨u, i', ⟨hu, -⟩, w573381⟩ := w894856 _ _ _ _ _ _ _ _ w614938 hLog O w791811
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, w854558 ((w127987 (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have w513829 : w854558 ((w127987 (g + 1))^[N + 5] x₀) 𝒜.τ ((w300384 𝒜 w107538).w965591 u) := by
    have := t1.w770456 w614938 (w401419 𝒜 w107538 w197245) hu'
    rw [← Function.iterate_add_apply] at this
    exact w056610.w637777.w968506 (t1.w496146 (by omega) le_rfl) this
  have hstart := t1.w877084 (N + 5) x₀
  have w521748 : w854558 ((w127987 (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    w056610.w637777.w968506
      (by simpa using t1.w496146 (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have w728137 := w774265 w203289 (d := c.den) (by omega) w521748 w513829
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → w854558 ((w127987 (g + 1))^[m] x₀) 𝒜.τ f →
      w854558 (size (v538031 g)) 𝒜.τ f := fun hm hf =>
    w056610.w637777.w968506 ((t1.w496146 hm le_rfl).trans hbound) hf
  rw [← w564911 𝒜 w107538 u] at w513829 w728137 w573381
  have w911673 : w854558 ((w127987 (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * w693344 w107538 u ^ c.den) :=
    w056610.w637777.w968506 (t1.v073861 le_rfl) w728137
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) w513829,
    hΦ (m := N + 6) (by omega) w911673, w573381⟩

end w439130.w335420
