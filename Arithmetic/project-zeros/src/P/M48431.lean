module
public import P.M09839
public import P.M16458
public import P.M74462
public import P.M97304
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w675028 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 : ℕ} [NeZero w272274],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∃ w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w196975)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
  obtain ⟨c, hc⟩ := w426205.w223940
  exact ⟨c, fun hN hR hlo w974735 J => hc hN hR hlo w974735 J⟩

theorem w409536 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    v173046.w040076 (Φ := Unit) (r := w021946 β r) (2 * r : ℝ≥0) (fun b => w763547 h η β r k₀ i (b.2 : ℕ)) () =
        v493898.w631223 (w021946 β r) ((w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η)
          ((w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η) ∧
      v493898.w631223 (w021946 β r) ((w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η)
          ((w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η) =
        fun l : Fin (w021946 β r + 1) => (w288658 β r : ℝ≥0) • (w137839 h η β r k₀ (v599355.w929785 r η k₀ i) (l : ℕ)).w321324 h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have w492960 : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [v173046.w040076, w763547, w495364, v493898.w631223, Pi.smul_apply, smul_eq_mul, w189047.w321324]
    split_ifs with hμ
    · have hd : ((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) w492960).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [v493898.w631223, w137839, w189047.w321324, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (w288658 β r : ℝ≥0) ≠ 0 := by
        unfold w288658
        exact_mod_cast (by omega : w021946 β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem w289851 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q : ℕ} [NeZero w272274] [NeZero Q],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (Φ := Φ) (β := β) (r := r) h η k₀ x).w321324 h η),
      ∃ w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w196975)
            ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) ∧
          (∀ v : v617641, w623087 (w803705 (Φ := Φ) (β := β) (r := r) v Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
            (w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
              (v173046.v493246 (fun _ : w386538 Φ β r => Q) v (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) w196975)))
            (w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)))) ∧
          ∀ i : Fin 3, w790130 (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q
            (w889322.v361912 fun x => (J x).tow223076.tow889322)) (sc.G ^ 2) (2 * w648824.v670591 sc 5) := by
  obtain ⟨c₁, hc₁⟩ := w675028
  obtain ⟨c₂, hc₂⟩ := w975962.w184003
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q _ _ hN hR hS J
  obtain ⟨w196975, w639965⟩ := hc₁ hN (w111917.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨w196975, w639965, fun v => ?_, hc₂ hN (w111917.mono (le_max_right _ _) hR) hS J w196975 w639965⟩
  have hρ : ((w288658 β r : ℕ) : ℝ) ≠ 0 := by
    have : w288658 β r ≠ 0 := by
      unfold w288658
      have := hN.w879364
      omega
    exact_mod_cast this
  have hn := w623087.smul ((w288658 β r : ℝ≥0)⁻¹) (v173046.w074270 (q' := fun _ : w386538 Φ β r => Q) v (2 * r : ℝ≥0) w639965)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end w920300.v468098.w137839
