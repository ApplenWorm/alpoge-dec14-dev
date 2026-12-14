import P.M21994
import P.M75209

namespace w588922

open Matrix Module

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : R →+ ℤ} {N d d' : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem w479928.v479103 (hτ : w479928 τ) (x : R) : 0 ≤ τ (star x * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hτ.pos x hx).le

private theorem w787703 [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : w479928 τ) {m : ℕ} (hm : m ≠ 0)
    {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hu : uᴴ * u = m • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)) :
    (AddMonoidHom.mk' (u *ᵥ ·) (mulVec_add u)).range.index = m ^ finrank ℤ (ι → R) := by
  let B : (ι ⊕ ι → R) →+ (ι ⊕ ι → R) →+ ℤ :=
    .mk' (fun x => .mk' (fun y => τ (star x ⬝ᵥ y)) fun y z => by rw [dotProduct_add, map_add]) fun x y => by
      ext z
      simp [star_add, add_dotProduct]
  have hB : ∀ x, B x x = 0 → x = 0 := fun x hx => by
    have h1 : ∑ a, τ (star (x a) * x a) = 0 := by
      rw [← map_sum]
      exact hx
    funext a
    by_contra h0
    exact (hτ.pos _ h0).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => hτ.v479103 (x b)).1 h1 a (Finset.mem_univ a))
  have h := w897663 hB (U := .mk' (u *ᵥ ·) (mulVec_add u)) (U' := .mk' (uᴴ *ᵥ ·) (mulVec_add uᴴ))
    (fun x y => by
      change τ (star (u *ᵥ x) ⬝ᵥ y) = τ (star x ⬝ᵥ uᴴ *ᵥ y)
      rw [star_mulVec, dotProduct_mulVec]) hm
    (fun x => by
      change uᴴ *ᵥ u *ᵥ x = m • x
      rw [mulVec_mulVec, hu, smul_mulVec, one_mulVec])
  have hr : finrank ℤ (ι ⊕ ι → R) = finrank ℤ (ι → R) * 2 := by
    simp [finrank_pi_fintype, add_mul, mul_two]
  rw [hr, pow_mul] at h
  exact Nat.pow_left_injective two_ne_zero h

private def v076777 (S : StarSubalgebra ℤ R) (β : Matrix ι ι R) (d : ℕ) : AddSubgroup (ι ⊕ ι → S) where
  carrier := {v | ∃ w : ι → R, ∀ i, (v (.inr i) : R) = ∑ j, β i j * v (.inl j) + d • w i}
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := fun ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w + w', fun i => by
    simp only [Pi.add_apply, AddMemClass.coe_add, hw, hw', mul_add, Finset.sum_add_distrib, smul_add]
    abel⟩
  neg_mem' := fun ⟨w, hw⟩ => ⟨-w, fun i => by
    simp only [Pi.neg_apply, NegMemClass.coe_neg, hw, mul_neg, Finset.sum_neg_distrib, smul_neg]
    abel⟩

theorem w374764.w168708 [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : w479928 τ) (S : StarSubalgebra ℤ R)
    (hS : ∀ x, d • x ∈ S → x ∈ S) (hd : d ≠ 0) (hd' : d' ≠ 0) (hc : d.Coprime d') {β : Matrix ι ι R}
    {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (h : w374764 β d d' u) (hu : ∀ i k, u i k ∈ S) (i k : ι) :
    ∃ y, β i k - d • y ∈ S := by
  obtain ⟨hm, c, c', w, hcc, hw⟩ := h
  let ε : S →ₗ[ℤ] R := S.subtype.toAddMonoidHom.toIntLinearMap
  have hε : Function.Injective ε := Subtype.val_injective
  have : Module.Finite ℤ S := Module.Finite.of_injective ε hε
  have : Module.IsTorsionFree ℤ S := hε.moduleIsTorsionFree ε ε.map_smul
  have hτ' : w479928 (τ.comp ε.toAddMonoidHom) :=
    ⟨fun x y => hτ.comm x y, fun x hx => hτ.pos x fun h0 => hx (Subtype.ext h0), fun x y => hτ.mul_le x y⟩
  let u' : Matrix (ι ⊕ ι) (ι ⊕ ι) S := .of fun a b => ⟨u a b, hu a b⟩
  have hu' : u'ᴴ * u' = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) S) := by
    ext a b
    have := congrFun (congrFun hm a) b
    simp only [mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply] at this ⊢
    split_ifs at this ⊢ <;> simpa [u'] using this
  let K : (ι ⊕ ι → S) →+ (ι ⊕ ι → S) := .mk' (c.map (Int.cast : ℤ → S) *ᵥ ·) (mulVec_add _)
  have hK : Function.Surjective K := fun v => ⟨c'.map (Int.cast : ℤ → S) *ᵥ v, by
    change c.map (Int.castRingHom S) *ᵥ c'.map (Int.castRingHom S) *ᵥ v = v
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_eq_one_comm.1 hcc, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec]⟩
  have hle : (AddMonoidHom.mk' (u' *ᵥ ·) (mulVec_add u')).range ≤ (v076777 S β d).comap K := by
    rintro _ ⟨x, rfl⟩
    have hx : ∀ a, (K (u' *ᵥ x) a : R) = ∑ l, (c.map (Int.cast : ℤ → R) * u) a l * x l := fun a => by
      change ((c.map (Int.cast : ℤ → S) *ᵥ u' *ᵥ x) a : R) = _
      rw [mulVec_mulVec]
      simp [mulVec, dotProduct, mul_apply, u']
    refine ⟨fun i => ∑ l, w i l * x l, fun i => ?_⟩
    have hi : ∀ l, (c.map (Int.cast : ℤ → R) * u) (.inr i) l =
        ∑ j, β i j * (c.map (Int.cast : ℤ → R) * u) (.inl j) l + d • w i l := fun l => congrFun (congrFun hw i) l
    change (K (u' *ᵥ x) (.inr i) : R) = ∑ j, β i j * K (u' *ᵥ x) (.inl j) + d • ∑ l, w i l * x l
    simp only [hx, hi, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
      mul_assoc]
    rw [Finset.sum_comm]
  have hi := AddSubgroup.index_dvd_of_le hle
  rw [AddSubgroup.index_comap_of_surjective _ hK, w787703 hτ' (mul_ne_zero hd hd') hu'] at hi
  obtain ⟨v, ⟨z, hz⟩, n, hn⟩ := w303945 (M := ι ⊕ ι → S) (P := ι → S)
    (by simp [finrank_pi_fintype, add_mul, two_mul]) hd hc hi
    (fun x => ⟨fun i => x (.inr i) - ∑ j, β i j * x (.inl j), fun i => by
      simp only [Pi.smul_apply, AddSubmonoidClass.coe_nsmul, mul_smul_comm, smul_sub, Finset.smul_sum,
        add_sub_cancel]⟩)
    (.mk' (fun v => v ∘ Sum.inl) fun _ _ => rfl)
    (fun v ⟨z, hz⟩ ⟨n, hn⟩ => by
      have hn' : ∀ j, v (.inl j) = d • n j := congrFun hn
      have hz' : ∀ i, (v (.inr i) : R) = d • (∑ j, β i j * n j + z i) := fun i => by
        simp only [hz, hn', AddSubmonoidClass.coe_nsmul, mul_smul_comm, smul_add, Finset.smul_sum]
      refine ⟨Sum.elim n fun i => ⟨_, hS _ (hz' i ▸ (v (.inr i)).2)⟩, funext fun a => ?_⟩
      rcases a with j | i
      · exact hn' j
      · exact Subtype.ext (hz' i))
    (Pi.single k 1)
  have hn' : ∀ j, (v (.inl j) : R) = (if j = k then 1 else 0) + d • (n j : R) := fun j => by
    have : v (.inl j) = (Pi.single k 1 : ι → S) j + d • n j := congrFun hn j
    rw [this, Pi.single_apply]
    split_ifs <;> simp
  refine ⟨-(∑ j, β i j * n j + z i), ?_⟩
  convert (v (.inr i)).2 using 1
  simp only [hz, hn', mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_smul_comm, smul_neg, smul_add, Finset.smul_sum, sub_neg_eq_add, add_assoc]

theorem w374764.w512830 (hτ : w479928 τ) {β : Matrix ι ι R} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (h : w374764 β d d' u)
    (i k : ι ⊕ ι) : τ (star (u i k) * u i k) ≤ (d * d' : ℕ) * τ 1 := by
  have h1 : ∑ a, τ (star (u a k) * u a k) = (d * d' : ℕ) * τ 1 := by
    have := congrArg τ (congrFun (congrFun h.1 k) k)
    rwa [mul_apply, map_sum, Matrix.smul_apply, one_apply_eq, map_nsmul, nsmul_eq_mul] at this
  rw [← h1]
  exact Finset.single_le_sum (fun a _ => hτ.v479103 (u a k)) (Finset.mem_univ i)

end w588922
