module
public import P.M03453
public import P.M48431
public import P.M98908
public import P.M87767
public import P.M67785
public import P.M67120

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w275768

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w928009 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q Q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → h * sc.T ^ 2 * Q₂ ≤ Q → w683295 ≤ Real.log w272274 →
    Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → w683295 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
    ∀ J₂ : ∀ x : w386538 Φ β r, w.w514595 sc Q₂ ((w053920 (β := β) h η k₀ x).w321324 h η),
      Le w961946 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)) (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)
        ((C * w648824.v670591 sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)))

theorem w477105 : w928009 := by
  obtain ⟨c₁, hK1⟩ := w137839.w675028
  obtain ⟨c₂, hK2⟩ := w137839.w416897
  obtain ⟨w319233, C₅, w438255⟩ := w137839.w093220
  refine ⟨max c₁ (max c₂ w319233), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q Q₂ _ _ _ R₀ hN hR w556976 hQ w020212 w778875 w550375 w100591 w777387 w056735
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ w319233))
  have w043364 := hR.mono ((le_max_left c₂ w319233).trans (le_max_right c₁ (max c₂ w319233)))
  have w804568 := hR.mono ((le_max_right c₂ w319233).trans (le_max_right c₁ (max c₂ w319233)))
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w439291 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.w776342
  have w156941 : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.w890138.le
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · haveI : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => w961946 (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [w646646]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646))
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hR.env.w935568
  have w646872 : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le w420040 (one_le_pow₀ w857782)
  have w205058 : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) w646872) hQ
  have w538395 : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left w205058 sc.w282656.le)
  have hS : w137839.w923560 β r sc w683295 US w272274 Q := ⟨w556976, w020212, w778875, w550375, w538395⟩
  obtain ⟨w196975, w639965⟩ := hK1 hN hR1 w020212 w778875 J
  have hB := hK2 hN w043364 hS hR₁ hR₂ J w196975 w639965
  have hL := fun α => w438255 hN w804568 hS hQ w100591 w777387 w056735 hY w196975 J₂ α
  have hc := v477383.w522502 (v477383.w854150 (v477383.w361091 hL)
    (v477383.w546029 (w137839.w919121 β r Φ Q₂))) (w137839.w919121 β r Φ Q)
  have hc' : Le w961946 (v477383.v663963 (w137839.w919121 β r Φ Q) (v477383.w546029 (w137839.w919121 β r Φ Q))
      (w889322.v361912 fun α => w137839.w683382 h η β r k₀ Q w196975 α))
      (v477383.v663963 (w137839.w919121 β r Φ Q₂) (v477383.w546029 (w137839.w919121 β r Φ Q₂))
        (w889322.v361912 fun α => w889322.v361912 fun b : Unit × Fin (w021946 β r + 1) => (J₂ (α, b.2)).tow223076.tow889322)) _ := hc
  have hn1 : w623087 (v477383.v663963 (w137839.w919121 β r Φ Q) (v477383.w546029 (w137839.w919121 β r Φ Q))
      (w889322.v361912 fun α => w137839.w683382 h η β r k₀ Q w196975 α))
      (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)) (w648824.v670591 sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : w623087 (v477383.v663963 (w137839.w919121 β r Φ Q₂) (v477383.w546029 (w137839.w919121 β r Φ Q₂))
      (w889322.v361912 fun α => w889322.v361912 fun b : Unit × Fin (w021946 β r + 1) => (J₂ (α, b.2)).tow223076.tow889322))
      (w889322.v361912 fun x => (J₂ x).tow223076.tow889322) 0 := fun X hX => by
    rw [dist_comm]
    exact v359527.w166798.w172387 (q := fun _ : w386538 Φ β r => Q₂) (fun x => (J₂ x).tow223076.tow889322) X hX
  have hfin := v477383.w958393 (v477383.w257263 hc' hn1) hn2
  refine v477383.w879698 hfin ?_
  set w917547 : ℝ := C₅ * w648824.v670591 sc 6 + C₅ * η * Real.sqrt (r * Θ * (w021946 β r + 1)) with w339190
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (w386538 Φ β r) : ℝ) = (N : ℝ) * ((w021946 β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), w917547 ^ 2) = Real.sqrt N * |w917547| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((w021946 β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (w021946 β r)]))
  have hsq : Real.sqrt (r * Θ * (w021946 β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((w021946 β r : ℝ) + 1) :=
    Real.sqrt_mul w156941 _
  have w630804 : Real.sqrt (Fintype.card (w386538 Φ β r)) = Real.sqrt N * Real.sqrt ((w021946 β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have w143865 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [w630804]; exact le_mul_of_one_le_right w143865 hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |w917547| ≤ |C₅| * w648824.v670591 sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((w021946 β r : ℝ) + 1))) := by
    have hpos : 0 ≤ w648824.v670591 sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((w021946 β r : ℝ) + 1)) := by positivity
    have : w917547 = C₅ * (w648824.v670591 sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((w021946 β r : ℝ) + 1))) := by
      rw [w339190, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs w143865
  have f2 : Real.sqrt N * (|C₅| * w648824.v670591 sc 6) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) * (|C₅| * w648824.v670591 sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) w439291)
  have w207706 : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((w021946 β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [w630804]; ring
  have w816711 : w648824.v670591 sc 6 ≤ w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r)) := le_mul_of_one_le_right w439291 hM1
  have w337210 : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (w386538 Φ β r)) := by positivity
  have w182488 : 0 ≤ w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by positivity
  nlinarith [f1, f2, w207706, w816711, w337210, w182488, abs_nonneg C₅]

end w920300.v468098.w275768
