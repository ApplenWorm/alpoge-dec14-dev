import P.M89658
import P.M40766
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

namespace v419745
variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w020453 (h : L.v502187) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have w004267 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast w004267.trans hρ

private theorem w531299 (h : L.v502187) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have w429335 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [w140411.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem w118969 (h : L.v502187) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.w883062.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have w377836 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := w020453 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have w004267 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have w766213 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have w801816 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.w963999
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [w140411.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [w140411.ε]; positivity
        gcongr
end v419745

open v419745 in
theorem w611934 : w156613 := by
  intro w869096 w501723 w694869 w389050 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk w971534 hD
    rep w002935 loc off w451665 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with w839225
  have two := w020453 h
  have cpos : 0 < c := by rw [w839225]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.w152852 (k⁻¹ • y) := w971534.smul k⁻¹
  obtain ⟨y₃, f₃, w560540, D₃, d₃⟩ :=
    A.w665973 (f1.v311397 c) (w560912.w750666 (k⁻¹ • y) c) 1
  have w501155 : w904492.w327685 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, w839225, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at w560540
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.w179796 k⁻¹ 0 y
    rw [w560912.w352774] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.v481252 g, w352097.w028290 w501155 g, ?_⟩, ?_⟩
  · change A.D (A.tow058570.v481252 g y₃) ≤ D
    rw [A.w316874 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).v311397 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.w969329 f1 c
      _ ≤ D := hD1
  refine (w869096 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.w987722.1
  have hπ' : L.π ≤ 1 / 1000 := h.w987722.2.1
  have m1 := (w389050 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have w568829 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [w568829] at m1
  have w080042 : L.S.w557519 P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := w694869 L.S P w E hP m1.1 hE.1
    have w951185 : 0 ≤ w113447 L.S a 0 := Real.sqrt_nonneg _
    have w238786 : w113447 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have w183657 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.w963999
      calc w113447 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ w951185 (w501723 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt w183657]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have w511275 : dist ((L.S.v749107 w a P E).v311397 c) (L.S.v749107 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := w118969 h w238786
      rwa [w839225, NNReal.coe_natCast]
    have d1 : dist (A.w420401 P y₃) (A.w420401 P ((k⁻¹ • y).v311397 c)) ≤ 2 := by
      refine ((A.w586893 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.w420401 P ((k⁻¹ • y).v311397 c)) ((L.S.v749107 w a P E).v311397 c) ≤ e := by
      rw [A.w757567]
      refine ((w560912.w743507 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.w420401 P y₃) (A.w420401 P ((k⁻¹ • y).v311397 c)) (L.S.v749107 w a P E),
      dist_triangle (A.w420401 P ((k⁻¹ • y).v311397 c)) ((L.S.v749107 w a P E).v311397 c) (L.S.v749107 w a P E)]
  have w773159 := (w389050 L.S P Z w a y₃ _ _ hP w080042).w305471 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := w002935 P hP
  have w126696 := (w389050 L.S P Z w a y₃ _ _ hP w773159).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    w451665 (by linarith)
  have w528707 : 0 ≤ L.S.w176568 (L.π + L.π + 100 * L.π) := by
    unfold v501792.w176568; positivity
  have w973725 := h.w987722.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have w677802 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.w176568 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.w176568 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := w531299 h
  refine (w389050 L.S P Z' w' a (g • y₃) _ _ hP w126696).w305471 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end w439130.w906888.w682013.v992012

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803

variable {n : ℕ} {σ : Type}

private theorem w375082 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem w371845 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (w308158 o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← w375082 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w308158]
  split_ifs <;> simp

private theorem w847071 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    w499190 (fun j : Fin n => w308158 o (α, j)) l = if l < o α then 1 else 0 := by
  rw [w499190, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [w308158]; split_ifs <;> rfl,
    w375082 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem w550340 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    w075803.v296260 n κ (fun j : Fin n => w308158 o (α, j)) = o α * κ := by
  rw [w075803.v296260, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    w371845 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem w972916 [Fintype σ] [DecidableEq σ] {A : v166225} (S : v501792 A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    w915440 S (fun q => (w308158 o q : ℝ)) (fun q => (w308158 o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [w915440, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (w308158 o (α, i) : ℝ) * v376252 σ n S.κ (α, i) (β, j) * w308158 o' (β, j) =
        (w308158 o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [v376252, Ne.symm hβ]) (by simp),
      ← w371845 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v376252, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    w371845 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem w920504 : w782695 := by
  intro A n S σ _ _ o ho
  have w450000 := S.w963999
  refine ⟨?_, ?_, fun α l => w847071 o (ho α) l, fun o' ho' => w972916 S ho ho', ?_⟩
  · simp only [w113447, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [w972916 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (w308158 o (α, i) : ℝ)).symm,
      w371845 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [w847071 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [w550340 o (ho _), w684347, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end w439130.w906888.w682013.v992012

end

end
