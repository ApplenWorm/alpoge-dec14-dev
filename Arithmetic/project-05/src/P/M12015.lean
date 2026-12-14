module
public import P.M62425
public import P.M67628

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

namespace w387633

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem v063837 (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem w129923 (u w : Fin 2 → E) :
    v095923 (fun i => (u i : F)) (fun i => (w i : F)) = ((v095923 u w : E) : F) := by
  simp [v095923]

omit [CharZero F] in
private theorem w841950 (a b : F) (u w : Fin 2 → F) :
    v095923 (a • u) (b • w) = a * b * v095923 u w := by
  simp only [v095923, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w339594 {δ : ℕ} {f : w247009 F δ} {h : w247009 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [w247009.lift, Pi.smul_apply, smul_eq_mul]
  rw [v063837, hf e, eval_mul, eval_C]

private theorem w585680 {δ : ℕ} {f : w247009 F δ} {h : w247009 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := w585680 hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w339594 hf, hx,
      w914416 F δ f a, smul_smul]

private theorem v679747 (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end w387633

theorem w636469 : w387633 := by
  intro F _ _ E δ f h c hc hf x
  unfold w247009.w504043
  rw [w387633.v679747]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := w387633.w585680 hf hc x i
  obtain ⟨b, hb, hj⟩ := w387633.w585680 hf hc x j
  have key := w387633.w841950 a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, w387633.w129923] at key
  have hE : ((v095923 (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      v095923 (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end w439130.w165611
