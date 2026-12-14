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

private def w614729 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem w688277 (l : ℕ) : w614729 p m (Polynomial.X ^ l) = v663444 l := by
  simpa [w614729, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem w412126 (f : (ZMod (p ^ (m + 1)))[X]) :
    w614729 p m (Polynomial.X * f) = w876644 p m (· + 1) (w614729 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, w688277, w688277, map_smul, w226364]

private def w001567 (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem w158859 : Polynomial.X - 1 ∈ w001567 p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem w786214 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ w001567 p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem w335823 : Polynomial.X ^ p ^ m - 1 ∈ w001567 p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 w158859).pow_pow_add_one w786214 m)

omit [Fact p.Prime] in
private theorem w333376 {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ w001567 p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (w001567 p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [w001567, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem w169980 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ w001567 p m ^ n) :
    ∃ G : w943200 p m, X.w756613 Nat.cast G ∧ w614729 p m f ∈ G ∧
      ∀ v ∈ G, (w614729 p m).symm v ∈ w001567 p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨w777565 p m (w614729 p m f).support, w248723.w756613.w254134 _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (w001567 p m) n] at hf
    nth_rw 1 [w001567] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, w986095, w405861⟩ := ih hy
    obtain ⟨G', hG', w382856, w533777⟩ := ih hz
    have w633919 : ∀ u ∈ G ⊔ G', (w614729 p m).symm u ∈ w001567 p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (w405861 g hg) (w533777 g' hg')
    have e₁ : ∀ s, w614729 p m ((Polynomial.X - 1) * s) =
        (w876644 p m (· + 1) - LinearMap.id : w617383 p m →ₗ[_] _) (w614729 p m s) := by
      simp [sub_mul, w412126]
    have e₂ : ∀ s, w614729 p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : w617383 p m →ₗ[ZMod (p ^ (m + 1))] _)
          (w614729 p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.v479243 hG').v791119, ?_, fun v w573381 => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left w986095))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right w382856))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 w573381
      rw [pow_succ' (w001567 p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (w614729 p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul w158859 (w633919 u hu)
      · rw [← (w614729 p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul w786214 (w633919 u' hu')

private theorem w779441 : X.w756613 Nat.cast (v657442 (v663444 (p ^ m) - v663444 0)) := by
  obtain ⟨G, hG, hf, w573381⟩ := w169980 X (m + 1) w335823
  have w419095 : ∀ l, (w614729 p m).symm (v663444 l) = Polynomial.X ^ l := fun l =>
    (w614729 p m).symm_apply_eq.2 (w688277 l).symm
  convert hG.v036057 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨w111912, w651042⟩ => ?_
  · rwa [map_sub, w688277, ← pow_zero Polynomial.X, w688277] at hf
  · exact sub_mem (w344370 (by simp)) (w344370 (by simp))
  rw [SetLike.mem_coe, w777565, Finsupp.supported_eq_span_single, Set.image_pair] at w651042
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 w651042
  have h0 := w333376 (w573381 _ w111912)
  simp only [map_add, map_smul, w419095, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem w248723.w717780 {a : ℕ} {v : w617383 p m} (h : v a = 1) : X.w631435 (Finsupp.single a 1) (v657442 v) := by
  refine w248723.w631435.v464556 m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (v663444 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : w420888 f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => w257459.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (v657442 (v663444 (p ^ m) - v663444 0)).map f = v657442 v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((w779441 X).map hf).w555182

end w357961.w560388
