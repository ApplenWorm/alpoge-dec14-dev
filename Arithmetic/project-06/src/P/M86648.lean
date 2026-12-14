module
public import P.M61427
import all P.M01697
import all P.M12460
import all P.M46191
import P.M66847
import P.M98406

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace w461327.E

abbrev w433119 (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def w460685 : w433119 p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def w516669 (v : Fin 2 → ZMod p) : w433119 p := if v 1 = 0 then none else some (-v 0 / v 1)

def w428181 (G : w892617 p) (l : w433119 p) : w433119 p := w516669 (G *ᵥ w460685 l)

noncomputable def w906365 : w433119 p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def w651081 (l : w433119 p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def w673039 (l : w433119 p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * w906365 l τ / ModularForm.discriminant τ

def w359749 : w433119 p → w892617 p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem w107499 (l : w433119 p) : w460685 l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [w460685] using congrFun h 0
  | some κ => exact fun h => by simpa [w460685] using congrFun h 1

@[simp] theorem w457218 (l : w433119 p) : w516669 (w460685 l) = l := by
  cases l <;> simp [w516669, w460685]

theorem w298360 {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : w516669 (k • v) = w516669 v := by
  simp only [w516669, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem w897677 {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • w460685 (w516669 v) := by
  unfold w516669
  split_ifs with h
  · refine ⟨v 0, fun h0 => w573381 ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [w460685, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [w460685]
      field_simp
    · simp [w460685]

theorem w432695 {G : w892617 p} (hG : G.det ≠ 0) (l : w433119 p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ w460685 l = k • w460685 (w428181 G l) :=
  w897677 fun h => w107499 l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem w635922 (G : w892617 p) {G' : w892617 p} (hG : G'.det ≠ 0) (l : w433119 p) :
    w428181 (G * G') l = w428181 G (w428181 G' l) := by
  obtain ⟨k, hk, e⟩ := w432695 hG l
  rw [w428181, ← mulVec_mulVec, e, mulVec_smul, w298360 hk]
  rfl

@[simp] theorem w749690 (l : w433119 p) : w428181 1 l = l := by simp [w428181]

theorem w911360 {G : w892617 p} (hG : G.det ≠ 0) : Function.Bijective (w428181 G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := w428181 G⁻¹) fun l => ?_)
  rw [← w635922 _ hG, nonsing_inv_mul _ hG.isUnit, w749690]

theorem w540583 {s : ZMod p} (hs : s ≠ 0) (l : w433119 p) : w428181 !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [w428181, w516669, w460685, hs, mul_comm]

theorem w800792 (l : w433119 p) : (w359749 l).det = 1 := by cases l <;> simp [w359749, det_fin_two]

theorem w685245 (l : w433119 p) : (fun i => w359749 l i 0) = w460685 l := by
  cases l <;> ext i <;> fin_cases i <;> simp [w359749, w460685]

theorem w246984 (v : Fin 2 → ZMod p) : w516669 v = none ↔ v 1 = 0 := by simp [w516669]

theorem w458100 (ψ : w892617 p) : w510283 1 ψ = w906365 (w516669 fun i => ψ i 0) := by
  funext τ
  unfold w510283 w516669
  split_ifs <;> first | rfl | contradiction

theorem w029155 (ψ : w892617 p) : w277434 ψ = w651081 (w516669 fun i => ψ i 0) := by
  simp only [w277434, w651081, w246984]

theorem w991462 (l : w433119 p) : w906365 l = w510283 1 (w359749 l) := by
  rw [w458100, w685245, w457218]

theorem w730155 (g : SL(2, ℤ)) (l : w433119 p) (τ : ℍ) : w673039 (w428181 (v040221 p g.1) l) (g • τ) = w673039 l τ := by
  have h := w341932 (ψ := w359749 l) (by rw [w800792]; exact one_ne_zero) g τ
  have e : (fun i => (v040221 p g.1 * w359749 l) i 0) = v040221 p g.1 *ᵥ w460685 l := by
    rw [← w685245]; rfl
  have e1 : (v040221 p g.1 * w359749 l) 1 0 = 0 ↔ w428181 (v040221 p g.1) l = none := by
    rw [w428181, w246984, ← e]
  have e2 : w359749 l 1 0 = 0 ↔ l = none := by cases l <;> simp [w359749]
  rw [w458100, w458100, e, w685245, w457218] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem w381132 (l : w433119 p) (τ : ℍ) : w906365 l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem w293332 (l : w433119 p) (τ : ℍ) : w673039 l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (w381132 l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem w262407 (l : w433119 p) : MDiff (w906365 l) := w991462 l ▸ w537057 1 _

theorem w847671 :
    ∃ V : w433119 p → PowerSeries (w012249 p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : w012249 p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - w651081 l) * w906365 l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : w012249 p ≃+* w012249 p) (s : ZMod p), s ≠ 0 →
        σ (w900210 p) = w900210 p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := w689272 (p := p)
  have d : ∀ l : w433119 p, (w359749 l).det ≠ 0 := fun l => by rw [w800792]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (w359749 l) 1) : w012249 p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - w651081 l) * w906365 l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [w458100, w029155, w685245, w457218] at this
  refine ⟨fun l => V (w359749 l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (w516669 fun i => (!![1, 0; 0, s⁻¹] * w359749 l * !![1, 0; 0, s] : w892617 p) i 0) = l.map (s * ·) := by
    cases l <;> simp [w516669, w359749, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * w359749 l * !![1, 0; 0, s] : w892617 p).det ≠ 0 := by
    rw [det_mul, det_mul, w800792]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (w824411 (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * w359749 l * !![1, 0; 0, s]) 1) : w012249 p) : ℂ) -
      ((PowerSeries.coeff n (V (w359749 (l.map (s * ·))) 1) : w012249 p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [w458100, w029155, e, sub_self] at this
  simpa only [sub_mul] using this

theorem w145180 (e : ℕ × ZMod p → ℤ) (w : w433119 p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (w516669 ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (w906365 l τ / qParam p τ ^ w651081 l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have w404670 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [w402213, w662149 (p := p)]
  have w588651 : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have w863614 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p w404670)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [w906365, w651081, ↓reduceIte, reduceCtorEq, w082665 w588651, w082665 (w863614 _),
    w030372, w063659, pow_one]
  generalize qParam p (τ : ℂ) = T at hT w404670
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, w631519⟩ := w718204 (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (w516003 hT κ).mul_left (w (some κ) : ℂ))).add
      ((w387988.v190323 (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, w516669]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, w516669, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have w777271 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, w777271, w777271, w631519,
    w348225 hw', mul_div_cancel_left₀ _ (pow_ne_zero _ w404670)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [w777271, w348225 (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ w404670, mul_zpow, hz, one_mul]

end w461327.E
