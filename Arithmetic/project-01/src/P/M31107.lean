import P.M85682

noncomputable section

open MvPolynomial w341306

namespace w675311.w493630
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem v504839 (G : Fin (s + 1) → v288669 N A) (j : Fin (s + 1)) (u : v288669 N A) : w258717 (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (w572068 s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem w846032 (G : Fin (s + 1) → v288669 N A) (j : Fin (s + 1)) (u : v288669 N A) {v : v288669 N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, w258717 (Function.update G j (u + v)) = w258717 (Function.update G j u) + C c * w258717 G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [v504839, v504839, w258717, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : w572068 s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem w122723 (Y : Matrix (Fin N) (Fin N) A) {f : v288669 N A} (h : f.IsHomogeneous d) (p : 0 < d) : (v089970 Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem w228837 (Y : Matrix (Fin N) (Fin N) A) (f g : v288669 N A) : v089970 Y (f + g) = v089970 Y f + v089970 Y g := by
  simp only [v089970, map_add, mul_add, Finset.sum_add_distrib]
theorem w744018 (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : v288669 N A) : v089970 Y (a • f) = a • v089970 Y f := by
  simp only [v089970, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem w582566 (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : w572068 s N A) : w393319 (Y + a • Z) F = w393319 Y F + C a * w393319 Z F := by
  simp only [w393319, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem v537254 (w582664 : w711768) (st : w519771) (ms : w800738) (tb : w416430) (pb : w729692) (w530770 : w145366) : v732650 := by
  intro s N n d a b k E _ _ _ _ F D w281695 ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, w772004, hG⟩ := w530770 s N n d a b E F w281695
  have w685942 : ∀ (f : v288669 N E) α, (w106649 D f).coeff α = D (f.coeff α) := fun f => ((w582664 N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F w281695.w248965).1
  have w058010 : ∀ β, w553143 d (w814801 D F) β = w106649 D (w553143 d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, w685942, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ w001567 d F := fun i => by
    obtain ⟨f, p, q⟩ := w281695.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, w001567] using q⟩
  choose Y hY using this
  have m1 : ∀ β, w106649 D (w553143 d F β) - v089970 (.of Y) (w553143 d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((w582664 N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (w122723 _ (hT β) w281695.pos)⟩
    rw [w001567, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (w553143 d F β) * g i l - X l ^ e * w553143 d (w814801 D F) β ∈ w001567 d F := h3 β l
    show _ ∈ w001567 d F
    convert (w001567 d F).sub_mem ((w001567 d F).sum_mem fun i (_ : i ∈ Finset.univ) => (w001567 d F).mul_mem_left (pderiv i (w553143 d F β)) (hY i l)) p using 1
    rw [w058010]
    simp only [mul_sub, Finset.sum_sub_distrib, v089970, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, w042049, w182631, -, -, -, w849435, w268965⟩ := pb s N d E G hh
  rw [← w772004] at w042049 w182631 w849435 w268965
  have w066881 : ∀ f ∈ Submodule.span E (Set.range (w553143 d F)), f ∈ Submodule.span E (Set.range G) ∧ w106649 D f - v089970 (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨w042049 β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [w106649, v089970]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : w106649 D (x + y) = w106649 D x + w106649 D y := MvPolynomial.ext _ _ fun α => by simp [w685942]
      rw [this, w228837, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : w106649 D (c • x) = c • w106649 D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [w685942, mul_comm]
      rw [this, w744018, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 w281695.ne
  choose c hc using fun j => w846032 G j (v089970 (.of Y) (G j)) (w066881 _ ((Submodule.smul_mem_iff _ hα).1 (w182631 α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [w582566, ((ms s N E F).2.2.2.1 d w281695.w248965).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos w281695.pos).ne'), w849435, w268965, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w772004, ← hc, add_sub_cancel]
end w675311.w493630
