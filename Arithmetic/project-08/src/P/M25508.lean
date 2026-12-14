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
  rw [w501155, ← mul_smul, mul_inv_cancel₀ (Λ.w955518 f).ne', one_smul]

theorem w101078 (f : ℕ) (x : w559729 M) : dist (w501155 Λ f x) x ≤ √M.v296260 / Λ.Q f + dist (x.v311397 f) x := by
  have Q := (Λ.w955518 f).ne'
  have clip : (Λ.Q f • x).v311397 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.v311397 f := by
    rw [← w560912.w936414 Q, w143928.Q, Nat.cast_mul, mul_comm]
  have round := w560912.w756577 (θ := 0) one_pos (Λ.Q f • x.v311397 f)
  refine (dist_triangle _ (x.v311397 f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.w955518 f)), ← w903466.v039638, w848454, w381057, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem w293448 (hq : 1 < Λ.q) (x : w559729 M) : Tendsto (w501155 Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [w143928.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((w560912.w805022 x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (w101078 Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.v296260).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M)

def v987712 (f : ℕ) : w628217 Λ M := (Λ.Q f)⁻¹ • (w215214 Λ N z f).v565840.w034975 Λ f

theorem w786168 (f : ℕ) (s : OnePoint K) : (v987712 Λ N z f).v892529 s = w397415 Λ N z s f := by
  rw [v987712, w628217.w407761, w569116.w209835, w397415]

theorem w472353 (f : ℕ) : w628217.w421156 N (fun v => w501155 Λ f (z v)) (v987712 Λ N z f) := by
  classical
  refine w904492.w359520.w181732 f ?_
  have e : Λ.Q f • w628217.v254319^[f] (v987712 Λ N z f) = (w215214 Λ N z f).v565840.w034975 Λ 0 := w628217.w028829 _ _ fun s => by
    rw [w628217.w407761, w904492.w359520.w881330, w786168, w397415, ← mul_smul, mul_inv_cancel₀ (Λ.w955518 f).ne', one_smul,
      Λ.w447324, w569116.w209835, Λ.v833934]
  rw [e]
  refine v999155.w882868 _ Λ _ _ (fun v => ((N.image (Λ.v485831 f)).equivFin.symm v).1) (fun v => ⟨fun w573381 => ?_, ?_⟩)
    (fun v => (w068609 _ _).2 rfl) fun v => (w848454 ..).symm
  · exact ⟨(N.image (Λ.v485831 f)).equivFin ⟨v, w573381⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem w125893 (c : w569116 M) (s : OnePoint K) : c.v892529 (w110438 (w004295 s)) = c.v892529 (v749107 s) := by
  rcases w585828 s with e | e
  · rw [e]
  · refine w560912.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).w407761 _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem w000977 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (w215214 Λ N z f).w932892 (w110438 (w004295 (Λ.v485831 f s))) := by
  classical
  have off : (w215214 Λ N z f).w932892 (v749107 (Λ.v485831 f s)) := ⟨w420380 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.v485831 f)).equivFin.symm v).2
    exact w904492.w359520.w594712 f (e.trans ((w068609 _ _).1 h)) ▸ hw⟩
  rcases w585828 (Λ.v485831 f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [v999155.v957874, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem w881085 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : w569116 M) :
    w530770 (v987712 Λ N z f) (c.w034975 Λ f) / ξ ≤ w628217.v748064 s (ξ⁻¹ • w397415 Λ N z s f) (c.w034975 Λ f) := by
  classical
  have card : (N.image (Λ.v485831 f)).card = N.card := Finset.card_image_of_injective N (w904492.w359520.w594712 f)
  have w130284 := w177853 (w215214 Λ N z f) (by convert card ▸ h2) (by rw [w554659]; exact one_ne_zero)
    (w000977 Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [w125893] at w130284
  rw [v987712, w126598, w569116.w034041, w569116.w221622, w397415, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.w955518 f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right w130284 (Λ.Q f).coe_nonneg

theorem w759629 (η : w628217 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → w569116 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).w034975 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ w305471 _ using fun n : ℕ => η.w973904 η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (w305471 n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem w700062 {h : w628217 Λ M} (hh : Tendsto (v987712 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : w559729 M} (hx : Tendsto (w397415 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : w628217 Λ M) : w530770 h η / ξ ≤ w628217.v748064 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := w759629 Λ η
  have w501155 : Tendsto (fun n => ξ⁻¹ • w397415 Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × w559729 M => p.1 • p.2) (w903466.v984805.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((w904492.w359520.w826453 (hh.comp hf) hc).div_const _) (w904492.w359520.w596960 s w501155 hc)
    fun n => w881085 Λ N z h2 hs hξ h0 (f n) (c n)

end w359520
end w357961.w080701
