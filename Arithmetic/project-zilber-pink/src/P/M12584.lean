import P.M44430

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem w774723 {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem w920146 {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : v721114 β m G) (hn : m ≤ n) : v721114 β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem w011285.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : w011285 β G) : w011285 β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine w774723 T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem w011285.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : w011285 β G) : w011285 β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem w975325 {G : MvPolynomial ι R} : w011285 (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem w723486 [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : v721114 β n G) : v721114 β' n (rename φ G) := by
  refine ⟨w011285.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem w877879 [Fintype ι] (x w : ι → F) (c : R) : v739766 x w (C c) = 0 := by
  simp [v739766]

private theorem w975201 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    v739766 x w (p + q) = v739766 x w p + v739766 x w q := by
  simp [v739766, mul_add, Finset.sum_add_distrib]

private theorem w874755 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    v739766 x w (p * q) = aeval x p * v739766 x w q + aeval x q * v739766 x w p := by
  simp only [v739766, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem w615568 [Fintype ι] (x w : ι → F) (l : ι) : v739766 x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [v739766, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem w172535 [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    v739766 x w (rename φ G) = v739766 (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, w877879, w877879]
  | add p q hp hq => rw [map_add, w975201, w975201, hp, hq]
  | mul_X p l hp => simp [w874755, w615568, hp, aeval_rename]

theorem w428452 (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (v288850 z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [v288850]
  | add p q hp hq => simpa [v288850] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold v288850 at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem w901450 [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    v739766 x w (v288850 z G) = v739766 (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [v288850, aeval_C, MvPolynomial.algebraMap_apply, w877879, w877879]
  | add p q hp hq =>
    unfold v288850 at hp hq ⊢
    rw [map_add, w975201, w975201, hp, hq]
  | mul_X p l hp =>
    have e := w428452 z x p
    unfold v288850 at hp e ⊢
    rw [map_mul, w874755, w874755, hp, e, w615568, aeval_X]
    cases l <;> simp [w877879, w615568]

theorem w575287 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (v288850 z G).totalDegree ≤ G.totalDegree := by
  rw [v288850, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem w011285.v288850 {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : w011285 v108763 G) :
    w011285 Prod.fst (v288850 z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [w974679.v288850, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine w774723 T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (v108763 (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, v108763, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (v108763 (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, v108763, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end w974679
