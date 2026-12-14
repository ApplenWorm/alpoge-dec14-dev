module
public import P.M21302

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 w006047

variable {E : w198150} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace v827334
variable (M : v827334 g w)

attribute [local instance] w837835 w879680

def w556663 (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.w551036.w889322 m fun i => (z i : E.K)

theorem w379203 (G : ℕ → ℕ) (w538962 : w077614 G) {m : ℕ} (hm : v992012 m M.w739387)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.w556663 m O) (w474133 : M.order ≤ O)
    (w494166 : (O' : Set (gen w)) = w036980 (w008211 O (map (algebraMap ℤ ℚ) M.w739387))) :
    M.w556663 (G m) O' := by
  obtain ⟨z, hz, w887369⟩ := hO
  let w619450 : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have w398159 : (w619450 : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have w477261 : (w619450 : Set E.K) = Submodule.span (w978860 M.w294808) (Set.range fun i => (z i : E.K)) := by
    rw [w398159, M.w162823 z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.w294808 fun i => (z i : E.K)), IsIntegral (w978860 M.w294808) x →
      aeval (R := ℤ) M.w294808 M.w739387 * x ∈ w619450 := by
    intro x hx hxi
    have hle : gen (Sum.elim M.w294808 fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← w051241]; exact (M.w663268 k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.w739387 • xl ∈ O := w474133 (M.w547734 (M.w572885 (x := xl) hxi))
    rw [← SetLike.mem_coe, w398159]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, v815315, aeval_map_algebraMap]
  obtain ⟨z₁, w591021, hz'⟩ := w538962 M.w551036 m (fun i => (z i : E.K)) M.w739387 w619450 w887369 hm M.w154907 w477261 hint
  let z' : Fin (G m) → E.K := z₁
  have w181343 : (Submodule.span (w978860 M.w294808) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [w494166, ← M.w131733 O M.w739387 M.w154907]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (w978860 M.w294808) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, w181343] at this
    exact this
  choose w954871 w147078 w109798 using hex
  have w808970 : (fun i => (w954871 i : E.K)) = z' := funext w109798
  refine ⟨w954871, ?_, w808970 ▸ (w591021 : M.w551036.w889322 (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← w181343, ← M.w162823 w954871, w808970]

theorem w247704 (G : ℕ → ℕ) (hR : v074912.v801307 G) {m : ℕ} (hdim : M.dim ≤ m)
    (w795580 : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.w556663 m M.order := by
  have hpos : 0 < M.v084464.dim := M.v084464.dim_pos
  have w005108 : M.v084464.dim ≤ m := M.v125588 ▸ w795580
  have w237745 : M.v084464.dim ≤ g := M.v125588 ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.v084464.basis ⟨i % M.v084464.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [w550569]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.w045246 ^ (i % M.v084464.dim) := by
      simp only [z, PowerBasis.coe_basis, v137130, IntermediateField.coe_pow, w815931]
    have hi : i % M.v084464.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := w077248 hsize (M.w541124 G hR hi)
    rw [← hcoe] at h
    exact h

theorem w327123 : (map (algebraMap ℤ ℚ) M.w739387).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.w245678.1

theorem w451058 : w978860 M.w294808 ≤ w978860 w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.w294808 k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.w294808 k
    rw [aeval_map_algebraMap]; rfl⟩

theorem w666334 {x : E.K} (hx : IsIntegral (w978860 M.w294808) x) :
    IsIntegral (w978860 w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.w451058).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem w377951 (l : ι) : IsIntegral (w978860 M.w294808) (w l) := by
  have h1 : IsIntegral (w978860 M.w294808) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.w617844 : MvPolynomial (Fin M.dim) ℚ →+* w978860 M.w294808).comp
      (map (algebraMap ℤ ℚ))), (M.w159042 l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (w978860 M.w294808) E.K).comp ((M.w617844 : MvPolynomial (Fin M.dim) ℚ →+*
        w978860 M.w294808).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.w294808).toRingHom :=
      RingHom.ext fun p => by
        show ((M.w617844 (map (algebraMap ℤ ℚ) p) : w978860 M.w294808) : E.K) = aeval M.w294808 p
        rw [w839282, aeval_map_algebraMap]
    rw [hc]
    have := (M.w866699 (M.eqn l) _).mp (M.w275331 l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := w978860 M.w294808) (A := E.K)
    (x := algebraMap ℚ (w978860 M.w294808) ((M.lead : ℚ)⁻¹))).mul h1
  have w713276 : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.w364104.ne'
  have heq : algebraMap (w978860 M.w294808) E.K (algebraMap ℚ (w978860 M.w294808) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ w713276, one_mul]
  rwa [heq] at h3

theorem w271630 {x : E.K} (hx : IsIntegral (w978860 w) x) :
    IsIntegral (w978860 M.w294808) x := by
  let T : Subalgebra (w978860 M.w294808) E.K := Algebra.adjoin (w978860 M.w294808) (Set.range w)
  have : Algebra.IsIntegral (w978860 M.w294808) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.w377951 l)
  have hle : ∀ a ∈ w978860 w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (w978860 M.w294808) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : w978860 w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have w254762 : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x w254762

end v827334
end w439130.w364882
