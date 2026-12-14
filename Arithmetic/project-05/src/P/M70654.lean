module
public import P.M41768
public import P.M55468

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w570727 {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ}
    (lam : Fin p → Fin g → E) (x : Fin g → L) (hx : ∀ b, ∑ a, lam b a • x a = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (y : ι → Fin g → E), (∀ j b, ∑ a, lam b a * y j a = 0) ∧
      x = ∑ j, c j • fun a => algebraMap E L (y j a) := by
  classical
  let B := Module.Basis.ofVectorSpace E L
  let s := Finset.univ.biUnion fun a => (B.repr (x a)).support
  refine ⟨s, inferInstance, fun j => B j, fun j a => B.repr (x a) j, fun j b => ?_, ?_⟩
  · have h := congrArg (fun u => B.repr u j) (hx b)
    simpa [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] using h
  · funext a
    have hs : (B.repr (x a)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun a => (B.repr (x a)).support) (Finset.mem_univ a)
    conv_lhs => rw [← B.linearCombination_repr (x a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs (fun i c => c • B i) (fun i _ => zero_smul E (B i))]
    rw [Finset.sum_apply, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def, mul_comm]

theorem w622398 (w902584 : w785084) (S : w192698) {Ω₁ : Type} [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {n p : ℕ} (hn : 0 < n)
    (lam : Fin p → Fin S.ω.g → S.E) (w300491 : Fin n → S.G.v294081 Ω₁)
    (hframe : ∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, lam b a * v a = 0) ↔
      ∃ D : Derivation S.E Ω₁ Ω₁, S.w911943 D (w300491 ⟨0, hn⟩) = fun a => algebraMap S.E Ω₁ (v a))
    {q : ℕ} (e : Fin q → Fin n × Fin p → Ω₁) (w297300 : Fin q → Fin n × Fin p)
    (w654133 : ∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a))
    (w477261 : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a), v = ∑ t, v (w297300 t) • e t)
    (z : Ω₁) (hz : ∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, lam b a • S.w911943 D (w300491 ⟨0, hn⟩) a = 0) → D z = 0) :
    IsAlgebraic (gen fun w777024 : Fin q × (Fin n × Fin p) => e w777024.1 w777024.2) z := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin n × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [w320174.w866150, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [w320174.w904248, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hW : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
      ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a), ∃ D, W D = v := by
    intro v w573381
    change v ∈ Submodule.span Ω₁ (Set.range W) at w573381
    rw [← LinearMap.coe_range, Submodule.span_eq] at w573381
    exact w573381
  obtain ⟨Y, w722820, w594193⟩ := w902584 S Ω₁ n p w300491 lam
  have w313435 : ∀ y ∈ Y, IsAlgebraic (gen fun w777024 : Fin q × (Fin n × Fin p) => e w777024.1 w777024.2) y := by
    intro y hy
    refine w468352 _ y fun s hs => w722820 s (fun D => ?_) y hy
    have hsum := w477261 (W D) (Submodule.subset_span ⟨D, rfl⟩)
    obtain ⟨D', hD'⟩ := hW (∑ t, s (W D (w297300 t)) • e t)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (w654133 t))
    refine ⟨D', ?_⟩
    funext i
    change s (W D i) = W D' i
    rw [hD']
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hs (t, i)]
  have w150941 : ∀ (D : Derivation S.E Ω₁ Ω₁) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.w911943 D (w300491 i0) a = algebraMap S.E Ω₁ (v b)) → ∀ b, v b = 0 := by
    intro D v w573381 b
    obtain ⟨u', hu'⟩ := w320174.w773106 lam v (S.w911943 D (w300491 i0)) w573381
    have hk : ∀ b, ∑ a, lam b a • (S.w911943 D (w300491 i0) a - algebraMap S.E Ω₁ (u' a)) = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E Ω₁ (u' a) = algebraMap S.E Ω₁ (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, w573381 b, h1, sub_self]
    obtain ⟨ι, _, c, y, hy, hxy⟩ :=
      w570727 lam (fun a => S.w911943 D (w300491 i0) a - algebraMap S.E Ω₁ (u' a)) hk
    choose w665140 w319989 using fun j => (hframe (y j)).1 (hy j)
    have hconst : S.w911943 (D - ∑ j, c j • w665140 j) (w300491 i0) = fun a => algebraMap S.E Ω₁ (u' a) := by
      change w320174.w772536 S (w300491 i0) (D - ∑ j, c j • w665140 j) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.w911943 D (w300491 i0) - ∑ j, c j • S.w911943 (w665140 j) (w300491 i0) = _
      simp only [w319989]
      funext a
      have h := congrFun hxy a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h ⊢
      linear_combination h
    rw [← hu' b]
    exact (hframe u').2 ⟨_, hconst⟩ b
  have hμ : ∀ b, ∀ v : Fin n × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E Ω₁ (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact w150941 D (fun b' => v (i0, b')) (fun b' => congrFun hD (i0, b')) b
  choose N tb yb halg hrep using fun b => w594193 _ (hμ b)
  set w101007 := fun w777024 : Fin q × (Fin n × Fin p) => e w777024.1 w777024.2
  have : CharZero (gen w101007) := charZero_of_injective_algebraMap (algebraMap ℚ (gen w101007)).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine w671996.w832477 fun D => ?_
  have hE : ∀ c : S.E, D (algebraMap S.E Ω₁ c) = 0 := fun c =>
    w671996.w787316 D
      (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := Ω₁)).tower_top (gen w101007))
  let D' : Derivation S.E Ω₁ Ω₁ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hE, smul_zero, add_zero,
          smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have w597482 : ∀ y ∈ (Y : Set Ω₁), D' y = 0 := fun y hy => w671996.w787316 D (w313435 y hy)
  have hy0 : ∀ b j, D' (yb b j) = 0 := fun b j =>
    w671996.w715105 D' w597482 (halg b j).2
  refine hz D' fun b => ?_
  have h := hrep b D'
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  simp [hy0]

end w387988.w430892.w642734
