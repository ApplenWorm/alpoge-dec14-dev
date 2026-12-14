import P.M97992
import P.M97843
import P.M96937
import P.M51786

set_option autoImplicit false
noncomputable section
namespace w399838.M.w851848
open w581521 Matrix
open w933418 (w277309 v083616)
theorem f670928 {F : ℕ → ℕ} (e2 : w240050.w348088) (g : w265480 F) (lin : w424436.w013658 F) : w612598 (w733626 F) := fun D R e s w140793 => by
  classical
  have := g.v157470 s.1
  have n := s.2.1.1
  obtain ⟨sq, w986238, -⟩ := e2 D e w140793
  have cm := fun x => (w986238 x).1.trans (w986238 x).2.symm
  have w302158 : ∀ i j, w123946 (F R) (e.map Complex.ofReal i j) := fun i j => (w561525.w099478.w186640 s (p := e.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (congrArg (Matrix.map · Complex.ofReal) sq)) (fun x => (cm x).symm) i j).up g.w636913
  refine ⟨fun i j => (w302158 i j).up, ?_⟩
  generalize e.map Complex.ofReal = E at cm w302158
  have c : Fintype.card (Fin D.n × Fin D.n) ≤ F R := by simpa using g.mul R n n
  let M : Matrix (Fin D.n × Fin D.n × Fin D.n) (Fin D.n × Fin D.n) ℂ := of fun q p =>
    (if p.1 = q.2.1 then (D.L.c q.1 p.2 q.2.2 : ℂ) else 0) - (if p.2 = q.2.2 then (D.L.c q.1 q.2.1 p.1 : ℂ) else 0)
  have hM : ∀ x, M *ᵥ x = 0 ↔ ∀ l, of x.curry * (D.L.c l).map Int.cast = (D.L.c l).map Int.cast * of x.curry := fun x => by
    simp [M, funext_iff, ← Matrix.ext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, sub_eq_zero, mul_comm (x _)]
  have z : ∀ (p : Prop) [Decidable p] i j k, w123946 R (if p then (D.L.c i j k : ℂ) else 0) ∧ (if p then (D.L.c i j k : ℂ) else 0) ∈ (⊥ : Top.w559729) :=
    fun p _ i j k => by
      split_ifs
      exacts [⟨w060607.w511838 (s.2.1.2 i j k) (by omega), intCast_mem _ _⟩, ⟨w060607.w031921 (by omega), zero_mem _⟩]
  have h := ((lin (F R) _ _ M 0 ⊥ (show 65536 ≤ F R by omega) c (fun _ _ => g.w392811 (z ..).1 (z ..).1) fun _ => w060607.w031921 (by omega)).1
    fun _ => ⟨zero_mem _, fun _ => sub_mem (z ..).2 (z ..).2⟩).1 (Function.uncurry E) ((hM _).2 fun l => show E * _ = _ * E by
      simpa [ad, Pi.single_apply] using cm (Pi.single l 1))
  obtain ⟨y, w223984, y2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {y | M *ᵥ y = 0 ∧ w424436.w734571 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.w559729)}
  have k := ((Submodule.finrank_le (Submodule.span ℂ {y | M *ᵥ y = 0 ∧ w424436.w734571 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.w559729)})).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)).trans c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (y2 ▸ h)
  have mv : ∀ a, (of y)ᵀ *ᵥ a = ∑ i, a i • y i := fun a => funext fun p => by simp [mulVec, dotProduct, mul_comm]
  obtain ⟨a, ha, w537118, -⟩ := ((lin (F (F R)) _ _ (of y)ᵀ (Function.uncurry E) ⊤ (show 65536 ≤ F (F R) by omega)
    ((Fintype.card_fin _).trans_le (by omega)) (fun p i => (w223984 i).2.1 p) fun p => (w302158 p.1 p.2).up).1
      fun _ => ⟨trivial, fun _ => trivial⟩).2 a ((mv a).trans ha)
  choose q hq using fun i p => IntermediateField.mem_bot.1 ((w223984 i).2.2 p)
  have w314287 : ((F (F R)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY : ∀ i p, (((((F (F R)).factorial : ℚ) * q i p).num : ℤ) : ℂ) = (F (F R)).factorial * y i p := fun i p => by
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (w262743 (K.P.w661304 (algebraMap ℚ ℂ) (hq i p ▸ (w223984 i).2.1 p))), ← hq]
    simp
  have l := g.v236714 (F (F R)) le_rfl
  refine ⟨_, fun i => a i / (F (F R)).factorial, fun i => of fun s t => (((F (F R)).factorial : ℚ) * q i (s, t)).num, fun i =>
    (g.w909664 (w537118 i) (by simpa using w060607.w511838 (K := ℂ) (c := (F (F R)).factorial) (by simpa using l) (by omega))).up, fun i x => ?_,
    Matrix.ext fun s t => ?_⟩
  · rw [ad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Matrix.ext fun s t => Int.cast_injective (α := ℂ) ?_)
    have := congrArg (((F (F R)).factorial : ℂ) * ·) (congrFun₂ ((hM _).1 (w223984 i).1 j) s t)
    simpa [mul_apply, hY, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  · refine (congrFun ha (s, t)).symm.trans ?_
    rw [mv, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ / _ * ((((((F (F R)).factorial : ℚ) * q i (s, t)).num : ℤ) : ℚ) : ℂ)
    rw [Rat.cast_intCast, hY, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ w314287]
    rfl
end w399838.M.w851848
