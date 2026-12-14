module
public import P.M19866

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

namespace w689945

variable (π : w689945 F B)

private def w562152 :
    w189907 B F.coord F.order →ₗ[B] (Fin g → F.w400530) × Fin g × F.w042895 → B where
  toFun s l := π.form l.2.2
    ⟨_, π.w382116.w772129 F.w867504 l.1 l.2.1 F.origin s.2⟩
  map_add' s t := by
    ext l
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    simp [add_div, mul_add]
  map_smul' b s := by
    ext l
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp [smul_div_assoc]

private theorem w154111 :
    π.w562152 ⟨F.coord F.origin ^ F.order, w067839 _ _ _⟩ = 0 := by
  ext l
  refine (congrArg (π.form l.2.2) (Subtype.ext ?_)).trans (map_zero _)
  simp [div_self (pow_ne_zero F.order (F.w867504 F.origin))]

private theorem w785594 (s : Fin (F.rank + 1) → w189907 B F.coord F.order)
    (γ : Fin (F.rank + 1) → (Fin g → F.w400530) × Fin g × F.w042895) :
    (Matrix.of fun i j => π.w562152 (s j) (γ i)).det = 0 := by
  have : IsDomain B := π.injective.isDomain (algebraMap B K)
  let one : w189907 B F.coord F.order := ⟨F.coord F.origin ^ F.order, w067839 _ _ _⟩
  have w578199 : ¬LinearIndependent B fun k => Option.elim k one s := fun h => by
    have := h.cardinal_le_rank.trans π.rank_le
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp w578199
  have hsum : ∑ j, c (some j) • π.w562152 (s j) = 0 := by
    have w313712 : π.w562152 one = 0 := π.w154111
    have h1 : π.w562152 (c none • Option.elim none one s) = 0 := by
      rw [map_smul]
      exact (congrArg _ w313712).trans (smul_zero _)
    have := congrArg π.w562152 hc
    rw [Fintype.sum_option, map_add, h1, zero_add, map_sum] at this
    simpa only [map_smul, Option.elim, map_zero] using this
  have w713276 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have w918091 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply π.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, w918091, one, Algebra.smul_def, F.w867504] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (w918091 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, w713276, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum (γ i)

end w689945

private theorem w801720 {M : Type} [AddCommGroup M] [Module B M] :
    Submodule.span T (Set.range fun s : M => (1 : T) ⊗ₜ[B] s) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | tmul a s =>
    rw [show a ⊗ₜ[B] s = a • ((1 : T) ⊗ₜ[B] s) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private theorem w971817 {π : w689945 F B} {𝒟 : w857924 F B T} (w926297 : w479461 F B T)
    (w592180 : π.w141924 𝒟) (z : T ⊗[B] w208618 B F.coord) :
    z ∈ 𝒟.v124024 F.order ↔ z ∈ LinearMap.range (w811641 F B T F.order) := by
  obtain ⟨-, -, -, w003287, w937357, -⟩ := w592180
  rw [← (w926297.2.2.2.2 F.order le_rfl).2 z]
  change (∀ c, 𝒟.pole c ^ F.order * z ∈ 𝒟.w667821 c) ↔ _
  simp only [w003287, w937357]

theorem w301609 : w595375 := by
  intro w365541 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ w926297 w592180 w015246 z γ
  have hmem : ∀ t, w811641 F B T F.order t ∈ 𝒟.v124024 F.order := fun t =>
    (w971817 w926297 w592180 _).2 ⟨t, rfl⟩
  let v : T ⊗[B] w189907 B F.coord F.order →ₗ[T] Fin (F.rank + 1) → T :=
    LinearMap.pi fun i => μ.form (γ i) ∘ₗ 𝒟.v690442 ∘ₗ
      (w811641 F B T F.order).codRestrict _ hmem
  let Φ := (Matrix.detRowAlternating (n := Fin (F.rank + 1)) (R := T)).compLinearMap v
  have hΦ : Φ.toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ s => (1 : T) ⊗ₜ[B] s)
      (fun _ => w801720) fun s => ?_
    have w573381 : ∀ j i, v ((1 : T) ⊗ₜ[B] s j) i =
        algebraMap B T (π.w562152 (s j) (γ i)) := fun j i =>
      w365541 R K g F B T π 𝒟 μ w592180 w015246 (s j) _ (LinearMap.baseChange_tmul _ _ _)
        (γ i).1 (γ i).2.1 (γ i).2.2
    change (Matrix.of fun j i => v ((1 : T) ⊗ₜ[B] s j) i).det = 0
    simp_rw [w573381]
    rw [← Matrix.det_transpose]
    refine ((RingHom.map_det (algebraMap B T) _).symm.trans ?_).trans (map_zero (algebraMap B T))
    exact congrArg _ (π.w785594 s γ)
  choose t ht using fun j => (w971817 w926297 w592180 _).1 (z j).2
  have hz : ∀ j, (w811641 F B T F.order).codRestrict _ hmem (t j) = z j := fun j =>
    Subtype.ext (ht j)
  rw [← Matrix.det_transpose]
  refine Eq.trans ?_ (congrArg (fun φ => φ t) hΦ)
  change _ = (Matrix.of fun j i => v (t j) i).det
  congr 1
  ext j i
  simp [v, hz]

end w439130.w611278.w141474
