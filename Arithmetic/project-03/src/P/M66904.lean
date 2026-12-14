module
public import P.M07391

noncomputable section
namespace w439130.w611278.Dual.w965863
open IntermediateField
open scoped NNReal

namespace w880081

variable {F : Type} [Field F] [Algebra w687479 F]

theorem w207281 (y : F) (n : ℕ) :
    KaehlerDifferential.D w687479 F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D w687479 F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def w767388 (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄w687479]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D w687479 F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄w687479]}

theorem v944768 {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄w687479]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem w767388.add {x z : F} (hx : w767388 v N x) (hz : w767388 v N z) : w767388 v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem w767388.mul {x z : F} (hx : w767388 v N x) (hz : w767388 v N z) : w767388 v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (v944768 hx.1 hz.2) (v944768 hz.1 hx.2)⟩

theorem w855094 {c : w687479} (hc : v (algebraMap w687479 F c) ≤ 1) : w767388 v N (algebraMap w687479 F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem w767388.pow {x : F} (hx : w767388 v N x) (n : ℕ) : w767388 v N (x ^ n) := by
  induction n with
  | zero => simpa using w855094 (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem w771508 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, w767388 v N (f j)) :
    w767388 v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (w767388 v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using w855094 (N := N) (c := 0) (by simp)) h

end w880081

open w880081 in
public theorem w619868 : w880081 := by
  intro E F _ _ _ _ _ _ v g p T i y β w768197 hfin hT hy hβ heq hrep
  set w744651 : Fin g → F := algebraMap E F ∘ T with w404670
  set T' : Fin g → F := Function.update w744651 i y with hT'
  let N : Submodule v.integer Ω[F⁄w687479] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D w687479 F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, w404670, Valuation.comap_apply] using hT.mem k
  have w857671 : ∀ k, w767388 v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have w860167 : w767388 v N y := by simpa [hT'] using w857671 i
  have w596273 : w767388 v N (w744651 i) := by
    have : w744651 i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (w860167.pow p).add (w771508 _ _ fun j hj =>
      (w855094 (hβ j (Finset.mem_range.1 hj))).mul (w860167.pow j))
  have w261452 : ∀ k, w767388 v N (w744651 k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact w596273
    · have := w857671 k
      rwa [hT', Function.update_of_ne hk] at this
  have w464836 : ∀ a : E, v (algebraMap E F a) ≤ 1 → w767388 v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map w687479 w687479 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact v944768 (by simpa [Valuation.comap_apply] using hb k) (w261452 k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap w687479 F (β j) * ((j : F) * y ^ (j - 1))
  have w706330 : KaehlerDifferential.D w687479 F (w744651 i) = h • KaehlerDifferential.D w687479 F y := by
    have : w744651 i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, w207281, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, w207281]
    simp only [mul_smul]
  have w231394 : AlgebraicIndependent w687479 w744651 :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom w687479 E F) (algebraMap E F).injective
  have w410606 : v359387 w687479 w744651 := by
    refine ⟨w231394, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin w687479 (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin w687479 (Set.range T)).map (IsScalarTower.toAlgHom w687479 E F) = adjoin w687479 (Set.range w744651) := by
      rw [adjoin_map, w404670, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin w687479 (Set.range T)).equivMap
      (IsScalarTower.toAlgHom w687479 E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D w687479 F (w744651 k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D w687479 F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', w706330]
    · simp [d, hT', Function.update_of_ne hk]
  have w365541 := (w768197 w687479 F g T').1 1 w744651 (Matrix.diagonal d) hrel
  have w713276 : v489398 w687479 1 w744651 ≠ 0 := (w768197 w687479 F g w744651).2.1.1 w231394
  have hne' : v489398 w687479 1 T' ≠ 0 := by
    intro h0
    apply w713276
    rw [w365541]
    simp only [v489398, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have w522993 : AlgebraicIndependent w687479 T' := (w768197 w687479 F g T').2.1.2 hne'
  refine ⟨((w768197 w687479 F g w744651).2.2 w410606).2.1 T' w522993, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have w926297 : w767388 v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    w771508 _ _ fun j _ => (w464836 (a j) (ha j)).mul (w860167.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 w926297.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end w439130.w611278.Dual.w965863
