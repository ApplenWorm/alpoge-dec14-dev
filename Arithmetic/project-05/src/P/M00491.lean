module

public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem w310208 {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← w795580, hw]
  ring

private theorem w841950 (a b : F) (x y : Fin 2 → F) : v095923 (a • x) (b • y) = a * b * v095923 x y := by
  simp only [v095923, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w241059 {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem w120849 {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace w247009

private theorem v229450 (f : w247009 F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact w310208 (f.homogeneous e) a x

private theorem w395634 (f : w247009 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, v229450, ← pow_mul, pow_succ]

private theorem w084675 (f : w247009 F δ) {a : F} {x : Fin 2 → F} (h : f.w504043 (a • x)) :
    f.w504043 x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [w395634, w395634, w841950] at hb
  simpa [ha] using hb

end w247009

open Classical in
private def w724202 (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem w358189 : Function.Injective (w724202 (F := F)) := by
  intro P Q h
  unfold w724202 at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have w307765 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [w120849 hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← w120849 hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ w307765]
      _ = P.rep := (w120849 hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← w241059 hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (w241059 hP).symm

theorem w155059 : w468787 := by
  intro F _ δ f S B hS hB
  have w102701 : w724202 '' {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold w724202
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, w241059 h] at hP
      exact f.w084675 hP
  unfold w247009.w153270
  calc _ = (w724202 '' {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep}).encard :=
        (w358189.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard w102701
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end w439130.w165611
