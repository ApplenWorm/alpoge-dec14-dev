module
public import P.M41737
public import P.M23016
import P.M58294

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
namespace w359520
variable {K : Type} [Field K] {M : w322504.{0} K} (Λ : w143928 K)

def w501155 (f : ℕ) (x : w559729 M) : w559729 M := (Λ.Q f)⁻¹ • w381057 (f * Λ.q ^ f) (Λ.Q f • x)

theorem w848454 (f : ℕ) (x : w559729 M) : Λ.Q f • w501155 Λ f x = w381057 (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [w501155, smul_smul, mul_inv_cancel₀ (Λ.w955518 f).ne', one_smul]

theorem w101078 (f : ℕ) (x : w559729 M) : dist (w501155 Λ f x) x ≤
    √M.v296260 / Λ.Q f + dist (x.v311397 f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.w955518 f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [w143928.Q, mul_comm]
  have h1 : dist (w501155 Λ f x) (x.v311397 f) ≤ √M.v296260 / Λ.Q f := by
    calc dist (w501155 Λ f x) (x.v311397 f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.v311397 f).v189190 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.v311397 f) := by
          rw [w501155, w381057, hR, w560912.w936414 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.v311397 f) ((Λ.Q f • x.v311397 f).v189190 1 0 one_pos) := by
          rw [w903466.v039638, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.v296260) := by
          gcongr
          exact w560912.w756577 one_pos _
      _ = √M.v296260 / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (w501155 Λ f x) (x.v311397 f) x]

theorem w293448 (hq : 1 < Λ.q) (x : w559729 M) : Tendsto (w501155 Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [w143928.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have w409173 : Tendsto (fun f : ℕ => dist (x.v311397 f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((w560912.w805022 x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => w101078 Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.v296260)).div_atTop hQ).add w409173)

private theorem w849545 {a : ℝ≥0} {u : ℕ → w559729 M} {y : w559729 M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [w903466.v039638] using hu.const_mul (a : ℝ)

private theorem w891624 (u : OnePoint K) : w004295 u 0 0 * (v749107 u).1 + w004295 u 0
    1 * (v749107 u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [w004295, v749107]

private theorem w589086 (t : OnePoint K) : w110438 (w004295 t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [w110438, w004295, Prod.ext_iff]

private theorem w574796 {u t : OnePoint K} (h : u ≠ t) :
    w004295 u 0 0 * (w110438 (w004295 t)).1 + w004295 u 0 1 * (w110438 (w004295 t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [w110438, w004295, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M)

def v987712 (f : ℕ) : w628217 Λ M := (Λ.Q f)⁻¹ • (w215214 Λ N z f).v565840.w034975 Λ f

theorem w786168 (f : ℕ) (s : OnePoint K) : (v987712 Λ N z f).v892529 s = w397415 Λ N z s f := by
  rw [v987712, w628217.w407761, w569116.w209835, w397415]

theorem w472353 (f : ℕ) : w628217.w421156 N (fun v => w501155 Λ f (z v)) (v987712 Λ N z f) := by
  classical
  have w613992 : Λ.Q f • w628217.v254319^[f] (v987712 Λ N z f) = (w215214 Λ N z f).v565840.w034975 Λ 0 := by
    refine w628217.w028829 _ _ fun s => ?_
    rw [w628217.w407761, w904492.w359520.w881330, w786168, w397415, smul_smul,
      mul_inv_cancel₀ (Λ.w955518 f).ne', one_smul, w143928.w447324, w569116.w209835]
    simp
  have H := v999155.w882868 (w215214 Λ N z f) Λ (N.image (Λ.v485831 f))
      (fun v => Λ.Q f • w501155 Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.v485831 f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun w573381 => ⟨(N.image (Λ.v485831 f)).equivFin ⟨v, w573381⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.v485831 f)).equivFin.symm w).2⟩)
    (fun v => w891624 _) (fun v => (w848454 Λ f _).symm)
  rw [← w613992] at H
  exact w904492.w359520.w181732 f H

omit [Infinite K] in
theorem w125893 (c : w569116 M) (s : OnePoint K) : c.v892529 (w110438 (w004295 s)) = c.v892529 (v749107 s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : w110438 (w004295 (OnePoint.infty : OnePoint K)) = (-1 : K) • v749107 OnePoint.infty := by
      simp [w110438, w004295, v749107]
    refine w560912.ext (funext fun a => ?_)
    simp only [w569116.v892529, w023178.w120855, h]
    exact w657597.w407761 _ _ (by norm_num)
  | coe a => simp [w110438, w004295, v749107]

omit [Infinite K] in
theorem w000977 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (w215214 Λ N z f).w932892 (w110438 (w004295 (Λ.v485831 f s))) := by
  classical
  refine ⟨w589086 _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.v485831 f)).equivFin.symm v).2
  show w004295 _ 0 0 * _ + w004295 _ 0 1 * _ ≠ 0
  refine w574796 ?_
  rw [← hwv]
  exact fun e => hs (w904492.w359520.w594712 f e ▸ hw)

theorem w881085 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : w569116 M) :
    w530770 (v987712 Λ N z f) (c.w034975 Λ f) / ξ ≤ w628217.v748064 s (ξ⁻¹ • w397415 Λ N z s f) (c.w034975 Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.w955518 f
  have hcard : (N.image (Λ.v485831 f)).card = N.card :=
    Finset.card_image_of_injective _ (w904492.w359520.w594712 f)
  have key := w177853 (w215214 Λ N z f) (by rw [hcard]; exact h2)
      (by rw [w554659]; exact one_ne_zero)
    (w000977 Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [w125893] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.w955518 f).ne']
  rw [v987712, w903466.w126598, w569116.w034041, w569116.w221622, w397415, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem w759629 (η : w628217 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → w569116 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).w034975 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => w628217.w973904 η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem w700062 {h : w628217 Λ M} (hh : Tendsto (v987712 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : w559729 M} (hx : Tendsto (w397415 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : w628217 Λ M) : w530770 h η / ξ ≤ w628217.v748064 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := w759629 Λ η
  have hl : Tendsto (fun n => w530770 (v987712 Λ N z (f n)) ((c n).w034975 Λ (f n)) / ξ) atTop
      (𝓝 (w530770 h η / ξ)) :=
    (w904492.w359520.w826453 (hh.comp hf) hc).div_const _
  have hr := w904492.w359520.w596960 s (w849545 (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => w881085 Λ N z h2 hs hξ h0 (f n) (c n)

end w359520
end w357961.w080701
