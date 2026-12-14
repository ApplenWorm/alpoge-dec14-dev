import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

namespace w777329

variable {A : v166225} {n : ℕ}

theorem w405455 (L : w140411 A n) : 0 ≤ L.ε := by
  unfold w140411.ε
  positivity

theorem w312673 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.h := by
  have w513829 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold w140411.h
  positivity

theorem w837146 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.w456622.2.2.1

theorem w479142 (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.w710721 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.w710721 Z w a y e' p' m' := by
  unfold v501792.w710721 v501792.w953472 v501792.w557519 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.w943592)),
    fun P hP w982678 => ⟨(hq P hP w982678).1, fun E hE => ((hq P hP w982678).2 E ?_).trans he⟩⟩
  unfold w395727 at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : w140411 A n} (hL : L.v502187) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z w512847
  obtain ⟨y, ⟨w971534, w761905, w738747⟩, hr⟩ := h Z w512847
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨w971534, w761905, w738747.trans hD⟩, w479142 _ hr (mul_le_mul_of_nonneg_right hc' (w405455 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (w837146 hL))⟩

theorem v665726 (hp : w289083) (L : w140411 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (hw : ∀ P, w999350 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨v166225.w152852.v665726, w904492.w327685.mono w080701.w936444.w253190 (Nat.zero_le _),
    by simp [A.w379477]⟩, ?_⟩
  unfold v501792.w710721 v501792.w953472 v501792.w557519
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have w167635 := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : w113447 L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [w113447, w915440]
  rw [h0, w196176] at w167635
  have w418967 : A.w420401 P 0 = 0 := w196176.1 (by rw [v166225.w466093]; exact w196176.2 rfl)
  rw [w167635, w418967, dist_self]
  simp

theorem w581994 (hp : w289083) {L : w140411 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z w512847
  obtain ⟨y, hy, hr⟩ := h Z w512847
  refine ⟨y, hy, ?_⟩
  unfold v501792.w710721 v501792.w953472 v501792.w557519 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP w982678 => ⟨(hq P hP w982678).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP w982678).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP w982678).2 E hE

theorem v993887 (hm : w792634) {L : w140411 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.v129527) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, v489398 w' α v = v489398 w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have w512847 : w931289 (Z' ∘ f) z 0 := by
    have := w439130.E.w730737.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ w512847
  refine ⟨y, hy, ?_⟩
  unfold v501792.w710721 v501792.w953472 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP w982678 => ?_⟩
  have off : w932892 (w060389 1 (Z' ∘ f)) (v987712 (fun v => v ∘ f) Z') 0 := by
    change w080701.v780494 (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [w080701.v780494]
  have w451665 : w673423 (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP w982678)).carry Z' _ w' 1 0 (fun α => w512847.1 α) off w451665

theorem v795282 (hf : v419745) (hb : w932280) {L : w140411 A n} (hL : L.v502187) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z w512847
  obtain ⟨y, R, ⟨w971534, -, hy⟩, hr⟩ := hB j Z w512847
  have hπ : 0 < L.π := hL.w987722.1
  have w887369 : L.S.w889322 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.w987722.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.w987722.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x w512847).1 L.S (fun _ => hz) P hP
    unfold w395727 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.w710721 Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact w479142 _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [w312673 hL]
  have off : w932892 (w060389 1 (v987712 id Z)) Z L.π := by
    change w080701.v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [w080701.v780494] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.w883062.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos w971534 hD hrep w887369
    (fun α => w512847.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.w987722.2.2.2.2.1) hsum
  refine ⟨y', hy', w479142 _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [w837146 hL]

end w777329

theorem w942025 : w519606 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => w777329.v795282 hf hb hL z hz hB j, fun z w =>
    ⟨w777329.v665726 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => w777329.mono hL h hD hc, fun f hf ha => w777329.w581994 hp h f hf ha,
        fun f z' w' hf hz hw => w777329.v993887 hm h f z' w' hf hz hw⟩⟩⟩

end w439130.w906888.w682013.v992012
