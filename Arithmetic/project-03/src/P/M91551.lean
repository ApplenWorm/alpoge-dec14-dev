module
public import P.M63656

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

private lemma w969050 {L F : Type} [Field L] [Field F] (z : v294081 L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold v294081.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma w085885 {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : v294081 L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (w953457 z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [w953457, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [w969050 z]
  rfl

private lemma w323695 {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma w910200 {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}
  {y : K} {H : ℝ} {q : 𝓑.v185394 → v566686 F K} {P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)}
  {z : v294081 P.L F}

private lemma w927861 {j : 𝓑.v185394} (hq : w712604 𝓑 y H (q j)) (b : 𝓑.v185394) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma w479869 (hq : ∀ j, w712604 𝓑 y H (q j)) (hn : w342859 𝓑 q)
    (hz : w112320 P z (Sum.elim q Empty.elim)) (a : 𝓑.v185394) {f : P.L} (hf : f ∈ z.A) :
    v239065 P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = v080867 (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (w927861 (hq j) b)
  let w961900 : Matrix 𝓑.v185394 𝓑.v185394 z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => v821038 P (.inl j) b) = z.A.subtype.mapMatrix w961900 := by
    ext j b
    rfl
  have w557112 : (Matrix.of fun j b => v821038 P (.inl j) b).det = (w961900.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have w107972 : z.val (w961900.det : P.L) ≠ 0 := by
    rw [w969050, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w961900]
    rw [← w969050 z]
    exact (hmem j b).2
  have hinv : ((w961900.det : P.L))⁻¹ ∈ z.A := hz.inv _ w961900.det.2 w107972
  have hentry : ∀ a' j, (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, w557112, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (w961900.adjugate a' j).2
  rw [v239065, w910200]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.w050415 _ f hf)

private abbrev w850579 (z : v294081 P.L F) : Subring (MvPolynomial 𝓑.v185394 P.L) :=
  (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype).range

omit [NumberField F] in
private lemma w202071 {p : MvPolynomial 𝓑.v185394 P.L} (hp : p ∈ w850579 z)
    (β : 𝓑.v185394 →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma w618353 {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.v185394 P.L) ∈ w850579 z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma w845211 (hq : ∀ j, w712604 𝓑 y H (q j)) (hn : w342859 𝓑 q)
    (hz : w112320 P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.v185394 P.L}
    (hp : p ∈ w850579 z) : w181392 P p ∈ w850579 z := by
  rw [w181392]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := w479869 hq hn hz a (w202071 hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma w040578 (hq : ∀ j, w712604 𝓑 y H (q j)) (hn : w342859 𝓑 q)
    (hz : w112320 P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    w593185 P f m ∈ w850579 z := by
  have w453135 : ∀ n, (w181392 P)^[n] (MvPolynomial.C f) ∈ w850579 z := by
    intro n
    induction n with
    | zero => exact w618353 hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact w845211 hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [w593185, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (w618353 hfac) (w453135 m)

private lemma w520211 (hq : ∀ j, w712604 𝓑 y H (q j)) (hn : w342859 𝓑 q)
    (hz : w112320 P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.v185394 P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = w593185 P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.v185394 z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.v185394 z.A) →+* PowerSeries (MvPolynomial 𝓑.v185394 P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, w593185 P f m ∈ w850579 z := w040578 hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem w762161 : w191786 := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, w236722, w416322⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := w520211 hq hn hz T w236722
  set ev : MvPolynomial 𝓑.v185394 z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← w236722, ← hT', PowerSeries.coeff_map,
      w085885]
    rfl
  · have hfl : ∀ a, v239065 P a (f : P.L) ∈ z.A := fun a => w479869 hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have w894832 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.v185394 P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (v239065 P a g) := w416322
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.v185394 z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [w323695, hT', w894832, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← w323695, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end w387988.w897473
