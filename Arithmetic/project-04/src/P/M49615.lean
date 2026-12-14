import Mathlib
import P.M55095
import P.M97642

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem w364762 (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem w465933 {de : ℕ} (s : K →+* L) (f : w247009 K de) (g : w247009 L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.v089970 (fun i => s (w i)) = c • fun i => s (f.v089970 w i) := by
  funext i
  fin_cases i <;> simp [w247009.v089970, hF, hG, eval₂_comp]

theorem w063078 (w646646 : w018216.v568754.v132643) {de : ℕ} (s : K →+* L) (f : w247009 K de)
    (g : w247009 L de) (hl : w018216.v568754.w076961 s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.v089970^[n] (fun i => s (v i)) = c • fun i => s (f.v089970^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := w063078 w646646 s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (w646646 L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      w465933 s f g a hF hG, smul_smul]

theorem w988263 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    w505077 (M.map s) j = (w505077 M j).map s := by
  simp [w505077, Matrix.map_apply]

theorem w483328 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (w505077 (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (w505077 M) F).map s := by
  have hA : w505077 (M.map s) = fun j => (w505077 M j).map s := funext (w988263 s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem w921569 (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    w623709 (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (w623709 u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [w623709, hinv]
  rw [w483328, w483328]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem w956719 (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * w458449 de Q = finrank ℚ L * w458449 de P := by
  have hc : w029893 de Q = a • fun p => s (w029893 de P p) := by
    funext p
    simp [w029893, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [w458449]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact w187230 K L _ s _

theorem w286362 {de : ℕ} (s : K →+* L) (f : w247009 K de) (g : w247009 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * w018216.v568754.v115716 g = finrank ℚ L * w018216.v568754.v115716 f := by
  have h := w956719 s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [w018216.v568754.v115716]
  rw [mul_add, mul_add, h]
  ring

theorem w987644 {de : ℕ} (s : K →+* L) (f : w247009 K de) (g : w247009 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have w635076 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have w444354 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      w458449 de (w623709 (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * w458449 de (w623709 u f.F f.G) := by
    intro u
    refine w956719 s de a ha _ _ fun i => ?_
    rw [hF, hG, w921569]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => w458449 de (w623709 u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, w458449 de (w623709 u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, w458449 de (w623709 u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ w444354]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, w458449 de (w623709 u g.F g.G))
        ≤ finrank ℚ K * w458449 de (w623709 (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) w635076.le
      _ = finrank ℚ L * w458449 de (w623709 u f.F f.G) := hu u
      _ = w458449 de (w623709 u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ w444354] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem w157299 (w646646 : w018216.v568754.v132643) (hM3 : w018216.v568754.w654583) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : w247009 K de) (g : w247009 L de) (hl : w018216.v568754.w076961 s f g) (v : Fin 2 → K)
    (w961853 : v ≠ 0) :
    (finrank ℚ K : ℝ) * w018216.v568754.w573381 g (fun i => s (v i)) = finrank ℚ L * w018216.v568754.w573381 f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have w401429 : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply w961853
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have w951282 := ((hC L g _ w401429).1).const_mul (finrank ℚ K : ℝ)
  have w975244 := ((hC K f v w961853).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.v089970^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := w063078 w646646 s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      w187230 K L (Fin 2) s _]
  rw [hseq] at w951282
  exact tendsto_nhds_unique w951282 w975244

end NF

end Lift

theorem w761269 (w646646 : w018216.v568754.v132643) (w253877 : w018216.v568754.w064955) (hM3 : w018216.v568754.w654583) : w018216.v568754.w849695 := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨w286362 s f g a ha hF hG, w987644 s f g a ha hF hG, fun v w961853 =>
    ⟨w157299 w646646 hM3 hde s f g ⟨a, ha, hF, hG⟩ v w961853, w063078 w646646 s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end w018216.M
