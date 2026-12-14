import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

namespace w503877

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w418679 [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem v248178 [w030724 k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : w030724 k F).w059386
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem w949928 [w030724 k F] [IsAlgClosed k] (hM : w458836) (hC : w620385)
    (P : w877358 k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.v121985 (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.v121985 (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have w842001 : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q w842001
    have w157548 := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at w157548
      exact hq w157548.symm
    have w795580 : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [w157548, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ w795580 hq'
    rw [← w157548, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem w388471 [w030724 k F] (hM : w458836) (hA : w290944) (hC : w620385)
    (hP : w478370) (P : w877358 k F) {g : F} (hg : P.v494659 0 g) :
    ∃ c : k, P.v494659 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : w030724 k F).w026728
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := w418679 halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have w783857 : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.v121985 (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have w713276 : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.v494659 0 (g - algebraMap k F c) := P.w305260 hM hA hg (P.w133803 hC c)
    have h2 := (P.w428718 w713276).mp h0
    have h3 : ¬ 1 ≤ P.v121985 (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨w713276, by omega⟩
  have := v248178 (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.v901826
  have w639332 : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.v121985 (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have w190203 : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.v121985 (a : F) = 0
    rw [← hq]
    exact w949928 hM hC P w783857 _ q rfl w190203
  have hz := P.w768506 hP
  have w333658 := P.w211839 hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have w220781 : P.v494659 (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.v901826 ^ i) := by
    apply P.w479887 hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := w639332 (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ w333658), hci.2, P.v182947 hM w333658, hz]
    omega
  have hcj := w639332 (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.w621548 hM w220781
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ w333658) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ w333658), hcj.2, P.v182947 hM w333658, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem v548843 (hE : w643451 k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem w783063 {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem w763949 (hE : w643451 k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := w783063 b hr
  obtain ⟨ψ, rfl⟩ := w783063 b hs
  exact ⟨φ, ψ, rfl⟩

private def w840058 (P : w877358 k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.w329091 }

private theorem w204454 {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem w861826 [w030724 k F] [w030724 k' F'] (hM : w458836)
    (hC : w620385) (w326255 : w420554) (hP : w478370) (hE : w643451 k F k' F')
    (P : w877358 k F) : ∃ P' : w877358 k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := v548843 (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (w840058 P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have w976842 : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have w922698 : P.v121985 P.v901826 = 1 := P.w768506 hP
  have w333658 : P.v901826 ≠ 0 := P.w211839 hP
  have w484762 : P.v901826 ∈ P.R := (w326255 k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.v901826, hRA _ w484762⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have w313712 : algebraMap F F' P.v901826 * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : w840058 P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.v901826 • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [w204454, b.linearCombination_repr, map_one, map_smul, ← w313712, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have w078812 : ((φ i : w840058 P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : w840058 P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have w112245 := (w326255 k F P _).mp w078812
      have h1 := hM k F P _ _ w333658 h0
      rw [hzi, hC k F P _ hi] at h1
      rcases w112245 with h | h
      · exact h0 h
      · omega
  obtain ⟨V, w030833, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have w313064 : ∀ y ∈ A, y ∈ V := fun y hy => w030833 hy
  have hzV : algebraMap F F' P.v901826 ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have w078838 : (algebraMap F F' P.v901826)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr w333658)
    · exact h
  refine ⟨⟨V, fun c => w313064 _ (w976842 c), fun h => w078838 (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => w313064 _ (hRA g hg)⟩
  by_contra w939040
  have w342035 : ¬ P.v494659 0 g := fun h => w939040 ((w326255 k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => w342035 (Or.inl h)
  have hneg : P.v121985 g < 0 := by
    by_contra h
    exact w342035 (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.v121985 g = -((m : ℤ) + 1) := ⟨(-P.v121985 g - 1).toNat, by omega⟩
  have hu0 : g * P.v901826 ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ w333658)
  have hu : P.v121985 (g * P.v901826 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ w333658), P.v182947 hM w333658, hm, w922698]
    push_cast
    ring
  have w020529 : (g * P.v901826 ^ (m + 1))⁻¹ ∈ P.R :=
    (w326255 k F P _).mpr (Or.inr (by rw [P.w926864 hM hu0, hu]; norm_num))
  have w759487 : (P.v901826)⁻¹ = g * P.v901826 ^ m * (g * P.v901826 ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply w078838
  rw [← map_inv₀, w759487, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (w313064 _ (hRA _ w484762)) m)) (w313064 _ (hRA _ w020529))



section w652623

variable [w030724 k F] [w030724 k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [w030724 k F]
  [w030724 k' F'] in
private theorem v683352 {P' : w877358 k' F'} {P : w877358 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem w719006 (hM : w458836) (w326255 : w420554) {P' : w877358 k' F'}
    {P : w877358 k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.v121985 u = 0) : P'.v121985 (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (w326255 k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (w326255 k F P _).mpr (Or.inr (by rw [P.w926864 hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((w326255 k' F' P' _).mp ((v683352 h).mpr hu1)).resolve_left hu'
  have h2 := ((w326255 k' F' P' _).mp ((v683352 h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.w926864 hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem w242054 (hM : w458836) (w326255 : w420554) (hP : w478370) {P' : w877358 k' F'}
    {P : w877358 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.v121985 (algebraMap F F' f) = P'.v121985 (algebraMap F F' P.v901826) * P.v121985 f := by
  have hz := P.w211839 hP
  have w922698 := P.w768506 hP
  set m := P.v121985 f
  have hu : f * P.v901826 ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.v121985 (f * P.v901826 ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.w674486 hM hz, w922698]; ring
  have hfe : f = (f * P.v901826 ^ (-m)) * P.v901826 ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.v901826 ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    w719006 hM w326255 h hu hu0, map_zpow₀, P'.w674486 hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem w993737 (hM : w458836) (w326255 : w420554) (hP : w478370) {P' : w877358 k' F'}
    {P : w877358 k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.v121985 (algebraMap F F' P.v901826) := by
  have hz := P.w211839 hP
  have w922698 := P.w768506 hP
  have hz' : algebraMap F F' P.v901826 ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.v901826 ∈ P.R := (w326255 k F P _).mpr (Or.inr (by rw [w922698]; norm_num))
  have h0 := ((w326255 k' F' P' _).mp ((v683352 h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.v121985 (algebraMap F F' P.v901826) = 0 := by omega
  have hinv : algebraMap F F' P.v901826⁻¹ ∈ P'.R := by
    refine (w326255 k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.w926864 hM hz', he]; simp
  have := ((w326255 k F P _).mp ((v683352 h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.w926864 hM hz, w922698] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem w679239 (hM : w458836) (w326255 : w420554) (hP : w478370) {P' : w877358 k' F'}
    {P : w877358 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.v494659 1 f) :
    P'.v494659 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [w242054 hM w326255 hP h h0]
  have := w993737 hM w326255 hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem w988090 (hM : w458836) (hA : w290944) (hC : w620385) (w326255 : w420554)
    (hP : w478370) {P' : w877358 k' F'} {P : w877358 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.v494659 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.v121985 (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.v121985 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => w388471 hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have w819175 : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.v494659 1 D := by
    refine P'.w479887 hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.w058150 hM (w679239 hM w326255 hP h (ha i)) (P'.w133803 hC (b i))
  have hnot : ¬ P'.v494659 1 y := by
    intro hy1
    have h2 : P'.v494659 1 (algebraMap k' F' C) := by
      have := P'.w305260 hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact w819175 (P'.w493646 hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have w112245 : P'.v494659 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.w133803 hC C) (P'.w826404 (by norm_num) hD)
  have h1 := w112245.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.v121985 y := fun h' => hnot (Or.inr h')
  omega

private theorem w599601 (hM : w458836) (hA : w290944) (hC : w620385) (w326255 : w420554)
    (hP : w478370) {P' : w877358 k' F'} {P : w877358 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.v494659 m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.v121985 (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.v121985 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.v121985 (algebraMap F F' P.v901826) * m := by
  have w713276 : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, w159613⟩ := φ.support.exists_min_image (fun i => P.v121985 (φ i)) w713276
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.v121985 (φ j)
  have w112245 : ∀ i, P.v494659 m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (w159613 i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.w211839 hP
  have w922698 := P.w768506 hP
  have w172296 : P.v121985 (P.v901826 ^ (-m)) = -m := by rw [P.w674486 hM hz, w922698]; ring
  set ψ := (P.v901826 ^ (-m)) • φ
  have hψ : ∀ i, P.v494659 0 (ψ i) := by
    intro i
    have := P.w058150 hM (Or.inr w172296.ge : P.v494659 (-m) (P.v901826 ^ (-m))) (w112245 i)
    simpa [ψ] using this
  have w241779 : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have w437907 : P.v121985 (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, w172296]; ring
  obtain ⟨hy0, hy⟩ := w988090 b hM hA hC w326255 hP h ψ hψ j w241779 w437907
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.v901826 ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have w057127 : P.v901826 ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, w112245, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr w057127) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr w057127) hy0, hy,
      w242054 hM w326255 hP h w057127, P.w674486 hM hz, w922698]
    ring

omit [w030724 k F] in
private theorem w885473 {φ : ι →₀ F} {P : w877358 k F} {m n : ℤ}
    (hm : (∀ i, P.v494659 m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.v121985 (φ j) = m)
    (hn : (∀ i, P.v494659 n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.v121985 (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem w360762 (hM : w458836) (hA : w290944) (hC : w620385) (w326255 : w420554)
    (hP : w478370) (hE : w643451 k F k' F') {P' : w877358 k' F'} {P : w877358 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.v121985 (algebraMap F F' P.v901826) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := w763949 hE b t
  have w846707 : t ≠ 0 := by
    intro h0; rw [h0, w877358.v511322] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact w846707 hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact w846707 hφψ
  obtain ⟨m, -, -, h1, w860464⟩ := w599601 b hM hA hC w326255 hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := w599601 b hM hA hC w326255 hP h ψ hψ
  rw [hφψ, P'.w620740 hM h1 h2, w860464, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := w993737 hM w326255 hP h; omega) ht

end w652623

private theorem w844979 [w030724 k F] [w030724 k' F'] (hM : w458836) (hA : w290944)
    (hC : w620385) (w326255 : w420554) (hP : w478370) (hE : w643451 k F k' F')
    (P' : w877358 k' F') (P : w877358 k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.v121985 (algebraMap F F' f) = P.v121985 f := by
  by_cases hf : f = 0
  · simp [hf, w877358.v511322]
  rw [w242054 hM w326255 hP h hf, w360762 hM hA hC w326255 hP hE h, one_mul]

private theorem w178818 [w030724 k F] [w030724 k' F'] (hM : w458836) (hA : w290944)
    (hC : w620385) (w326255 : w420554) (hP : w478370) (hE : w643451 k F k' F')
    (P₁ P₂ : w877358 k' F') (P : w877358 k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply w877358.w906786
  ext y
  rw [w326255 k' F' P₁ y, w326255 k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, w877358.v494659]
  obtain ⟨φ, ψ, hφψ⟩ := w763949 hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, w155329, w089525, w287514⟩ := w599601 b hM hA hC w326255 hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', w073998, w853948⟩ := w599601 b hM hA hC w326255 hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, w508750, -, w023158⟩ := w599601 b hM hA hC w326255 hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, w640144⟩ := w599601 b hM hA hC w326255 hP h₂ ψ hψ
  have hm := w885473 ⟨hm₁, w155329⟩ ⟨hm₂, w508750⟩
  have hn := w885473 ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.v121985 y = m₁ - n₁ := by
    rw [hφψ, P₁.w620740 hM w089525 w073998, w287514, w853948, w360762 hM hA hC w326255 hP hE h₁]; ring
  have o₂ : P₂.v121985 y = m₂ - n₂ := by
    rw [hφψ, P₂.w620740 hM w089525 w073998, w023158, w640144, w360762 hM hA hC w326255 hP hE h₂]; ring
  simp only [w877358.v494659, hy, false_or, o₁, o₂, hm, hn]

end w503877

theorem w815305 : w923308 := by
  intro _ hM hA hC w326255 hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (w326255 k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : w877358 k F :=
        { R := P'.R.comap (algebraMap F F')
          w329091 := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.w329091 _
          ne_top := htop }
      exact ⟨P, rfl, w503877.w844979 hM hA hC w326255 hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := w503877.w861826 hM hC w326255 hP hE P
    exact ⟨P', hP', fun Q hQ => w503877.w178818 hM hA hC w326255 hP hE Q P' P hQ hP'⟩

end w439130.w902588
