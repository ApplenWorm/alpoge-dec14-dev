module
public import P.M51105
public import P.M38419

@[expose] public section

noncomputable section
namespace w387988.w430892.w990336
open MvPolynomial w439130.V.w618655

theorem w104209 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w622437 {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem w182429 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, w440010 (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with w428303
  let w155750 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let w013014 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have w441061 : ∀ p, w155750 p = 0 → w013014 p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show w013014 P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := w155750.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := w155750.rangeRestrict.toRingHom
  have hf : Function.Surjective f := w155750.rangeRestrict_surjective
  let w739915 : S0 →+* L := RingHom.liftOfSurjective f hf ⟨w013014.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (w441061 p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have w366450 : ∀ p, w739915 (f p) = w013014 p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have w835870 : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [w155750]⟩
  have w009096 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have w339655 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change w155750 p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [w155750] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show w155750 (X none) = u by simp [w155750]]; exact w009096
      | some k => rw [show w155750 (X (some k)) = y k by simp [w155750]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion w339655).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have w123695 : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact w835870 k)
  have w522375 : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, w835870 k⟩)
      | inr i => exact w622437 w123695 (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := w100154.v973109 (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact w522375 s⟩) w739915 (by rw [map_one]; exact one_ne_zero)
  have w002407 : ∀ s : S0, ψ (Subalgebra.inclusion w339655 s) = w739915 s := fun s => RingHom.congr_fun hψ s
  let w083519 : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (w083519 (Sum.inr i))
  have hgy : ∀ k, ψ (w083519 (Sum.inl k)) = y' k := fun k => by
    have : w083519 (Sum.inl k) = Subalgebra.inclusion w339655 (f (X (some k))) := Subtype.ext (by simp [w083519, f, w155750])
    rw [this, w002407, w366450]
    simp [w013014]
  have hgu : ψ ⟨u, w009096⟩ = α := by
    have : (⟨u, w009096⟩ : S1) = Subalgebra.inclusion w339655 (f (X none)) := Subtype.ext (by simp [f, w155750])
    rw [this, w002407, w366450]
    simp [w013014]
  have hcomp : ψ ∘ w083519 = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval w083519 F : S1) : K) = 0 := by
      rw [← hF]
      exact w104209 S1.val.toRingHom w083519 F
    have h0 : aeval w083519 F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ w083519) F := by rw [hcomp]
      _ = ψ (aeval w083519 F) := (w104209 ψ w083519 F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * w083519 (Sum.inr i)) = ⟨u, w009096⟩ := Subtype.ext (by simp [w083519, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * w083519 (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end w387988.w430892.w990336
