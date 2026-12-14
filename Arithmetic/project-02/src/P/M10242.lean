import P.M31453

noncomputable section
namespace w439130.v240138.w491837
open w563048.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def w059637 (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem w406920 (f : L) (P : W[X]) : w059637 W f P = aeval f (P.map (algebraMap W K)) := rfl

def w649606 (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem w659319 (f : L) (P : W[X]) : (w649606 W f P : L) = w059637 W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem w250700 (V : v005280 L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    w059637 W f P ∈ V.V ∧ V.v040221 (w059637 W f P) = aeval (V.v040221 f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.w315292 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : w059637 W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [w406920, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.w574632 ha (pow_mem hf n), V.w297342 hf, V.w369072]

theorem w503447 (V : v005280 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.v040221 (∑ i ∈ s, g i) = ∑ i ∈ s, V.v040221 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.w156057]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.w315292 h1 h2.1, h2.2]⟩

theorem w448386 (V : v005280 L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.v040221 f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.v040221 (w059637 W f P) ≠ 0 := by
  rw [(w250700 V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem w842780 {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', w388255 f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : v005280 L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.v040221 f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, w388255 f (w * β a) ((q a).map (algebraMap W K))) (w190203 : ∀ a, (q a).map (residue W) = 0) :
    V.v040221 w = 0 := by
  classical
  set ι := w649606 W f with hι
  have w592256 : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (w659319 f _).symm)
  have w710418 : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (w659319 f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← w710418, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, w592256, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have w406952 : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have w694113 : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, w406952, w694113]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : w059637 W f p.det * w = ∑ a, w059637 W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← w659319, ← w659319]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have w221876 : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, w190203]
  have hD' := w250700 V hf p.det
  have hlhs := V.w574632 hD'.1 hw
  rw [h3] at hlhs
  have w220495 : ∀ a, w059637 W f (R a) * β a ∈ V.V ∧ V.v040221 (w059637 W f (R a) * β a) = 0 := fun a => by
    have hr := w250700 V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.w574632 hr.1 (hβ a), hr.2, w221876, map_zero, zero_mul]
  rw [(w503447 V _ _ fun a _ => (w220495 a).1).2, Finset.sum_eq_zero fun a _ => (w220495 a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (w448386 V hf hT hD)

end w439130.v240138.w491837
