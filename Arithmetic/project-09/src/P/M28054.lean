module

public import P.M39982
import P.M01067

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

private def w614729 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] w617383 p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem w688277 (l : ℕ) : w614729 p m (Polynomial.X ^ l) = v663444 l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem w412126 (f : (ZMod (p ^ (m + 1)))[X]) :
    w614729 p m (Polynomial.X * f) = w876644 p m (· + 1) (w614729 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, w688277, w226364]

private def w001567 (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem w158859 : Polynomial.X - 1 ∈ w001567 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem w786214 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ w001567 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem w335823 : Polynomial.X ^ p ^ m - 1 ∈ w001567 p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one w786214 (SModEq.sub_mem.2 w158859) m)

omit [Fact p.Prime] in
private theorem w333376 {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ w001567 p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (w001567 p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [w001567, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem w169980 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ w001567 p m ^ n) :
    ∃ G : w943200 p m, X.w756613 Nat.cast G ∧ w614729 p m f ∈ G ∧ ∀ v ∈ G, (w614729 p m).symm v ∈ w001567 p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .w254134 (w614729 p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (w876644 p m (· + 1) - LinearMap.id : w617383 p m →ₗ[_] _) (w614729 p m g) =
        w614729 p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, w412126]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (w614729 p m g) =
        w614729 p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (w001567 p m)] at hf
    conv at hf => enter [1, 1]; rw [w001567, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, w649716, w611110⟩ := ih hy
    obtain ⟨G', hG', w015573, w401765⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (w614729 p m).symm v ∈ w001567 p m ^ n := fun v w573381 => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 w573381
      exact map_add (w614729 p m).symm u u' ▸ add_mem (w611110 u hu) (w401765 u' hu')
    refine ⟨_, (hG.v479243 hG').v791119, ?_, fun v w573381 => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left w649716, rfl⟩ ⟨_, Submodule.mem_sup_right w015573, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 w573381
      rw [← (w614729 p m).apply_symm_apply u, ← (w614729 p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (w001567 p m)]
      exact add_mem (Ideal.mul_mem_mul w158859 (sub u hu)) (Ideal.mul_mem_mul w786214 (sub u' hu'))

private theorem w779441 : X.w756613 Nat.cast (v657442 (v663444 (p ^ m) - v663444 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (w614729 p m).symm (v663444 0) = 1 := by rw [← w688277, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (w614729 p m).symm (v663444 (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← w688277, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := w169980 X (m + 1) w335823
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.v036057 {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (w344370 (by simp)) (w344370 (by simp))⟩) fun v w573381 => ?_
  obtain ⟨w573381, hs⟩ := w573381
  rw [w777565, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := w333376 (sub _ w573381)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem w248723.w717780 {a : ℕ} {v : w617383 p m} (h : v a = 1) : X.w631435 (Finsupp.single a 1) (v657442 v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.w631435 (Finsupp.single (p ^ m) 1) (v657442 (v663444 (p ^ m) - v663444 0)) := by
    refine .v464556 m ((w779441 X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact w344370 (by simp)
    · exact w344370 (by simp [hq.symm])
  let f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (v663444 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have w454806 : ∀ u, f u = u (p ^ m) • v663444 a - u 0 • v.erase a := fun _ => rfl
  have hf : w420888 f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [w454806]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using w344370 (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine w257459.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra w713276
        exact hl' (by simp [hl, w713276])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (v663444 (p ^ m) - v663444 0) = v := by
    rw [w454806]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((w756613.w806026 (Submodule.fg_span_singleton _) h₁).map hf).w555182
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end w357961.w560388
