import P.M55092
import P.M84066
import P.M21490

set_option autoImplicit false
noncomputable section
namespace w399838.w693945
open w581521 Matrix Module NumberField L w248003 w209888.R
open w209888 (v785893)
open scoped IntermediateField
variable {D : w063846} {ε : w427199 D.n ℂ} {R : ℕ} {z : ℂ}
theorem w130284 (a : w295602 D.n ℂ) : a ∈ v015092 ⊤ := w101330.2 fun _ => trivial
theorem w749513 (D : w063846) : w496833 D.L (v015092 ⊤) := ⟨fun _ _ _ _ => w130284 _, fun x h a _ => by
  rw [v027078, w891079, (ext_iff_mulVec.2 fun b => by rw [w605519, zero_mulVec]; exact neg_eq_zero.2 (h b (w130284 b)) : w581521.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (w082310 (v286093.w536226 (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => w130284 _, h.2.2⟩⟩
theorem w702445 (h : v785893 D ε) : w609625 D.L (v015092 ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ w059037 D.L a b = w059037 D.L a b := fun a b u => by rw [w059037, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, w486892.1 (w608183.w123324.w219475 h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => w130284 _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.w344644.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (w130284 a) _ v this, _, i a _ this⟩
theorem w521887 {s : Finset (w427199 D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ v785893 D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (w749513 D).v989340
  (Finset.card_le_card fun ε m => (b ε).2 (w702445 ((h ε).1 m))).trans a
theorem w218951 (h : v785893 D ε) : w608183.w789840 (w825663 D.L ℤ).det.natAbs ε := by
  simpa using w608183.w760293.w217628 (q := 1) (q' := 1) (N := 1) (w608183.w760293.w122128 (w608183.w760293.w145191 (w702445 h) (w749513 D))) (w702445 h) (w749513 D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [w891079, mul_assoc (w581521.ad _ _ _), w608183.w123324.w277943 h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem w171302 (D : w063846) : 0 < (w825663 D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem w959759 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (w825663 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := w825663 D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem w755483 : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.w134706 c (m * z) := by
  obtain ⟨P, p0, -, pc, w044465⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [w044465, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z w044465, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem w216759 (w378702 : w621504) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ w581013 r (w248003.w239167 ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := w755483 h
  obtain ⟨P, p0, pd, -, w044465⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have w555943 := (Polynomial.aeval_map_algebraMap ℚ z P).trans w044465
  have a : IsAlgebraic ℚ z := ⟨_, q0, w555943⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z w555943) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.w086941 ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.w455086 (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((w378702 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.w032595.w044710 (E.w032595.v237384 (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end w399838.w693945
