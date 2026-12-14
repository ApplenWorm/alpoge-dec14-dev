import P.M73138
import P.M01950
import P.M77392

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z MvPolynomial
open w810138.F (w340002 w071643)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem w476376 (g : w265480 F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.w349825 g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem w068788 (h : y ∈ w249891 η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact w621369 h _ e
theorem w788286 {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem v930451.v072991 (h : v930451 R η I) : w328365 η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem v930451.v376620 (h : v930451 R η I) (e : w071643 w340002 y = w071643 w340002 η) : v930451 R y I := by
  have a : y ∈ w249891 η := by rw [w249891, ← e]; exact w748587
  have b : η ∈ w249891 y := by rw [w249891, e]; exact w748587
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (w621369 (w045421 I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (w788286 y c Q).symm.trans (w068788 a _ ((w788286 η c Q).trans q.2.1)),
      fun u => q.2.2 ((w788286 η c _).symm.trans (w068788 b _ ((w788286 y c _).trans u)))⟩⟩
theorem w042251 [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem w937718 (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ w340002, τ a = a) : w071643 w340002 (τ ∘ η) = w071643 w340002 η := by
  have e : ∀ Q : MvPolynomial κ w340002, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[w340002] ℂ) Q).symm
  exact v557380 (w853200.2 fun Q q => by rw [e, q, map_zero]) (w853200.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem w919055 {k : IntermediateField ℚ ℂ} {x : κ → k} : w810138.w250134.Indep x R ↔ w810138.w250134.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem w476998 {z : ℂ} (h : w123946 R z) : z ∈ w340002 := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem w959146 (b : w524132 R) : v071449 R (1 : MvPolynomial κ ℂ) :=
  w060607.w907492 (Int.cast_one (R := ℂ) ▸ w060607.w511838 (by exact_mod_cast K.P.v224196 b) (K.P.v224196 b))
theorem v191352 : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : w135584) (b : w524132 R) (n : Fintype.card κ ≤ R) (h : v930451 R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, v071449 R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem v930451.v308409 : v930451 (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (w214441 6 R)) fun i => w541192 5 1 R ▸ q s κ η I _ (w367014 b (w214441 1 R)) (n.trans (w214441 1 R))
    (h.mono (w214441 1 R)) _ (K.w621070 b n (w959146 b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem v930451.ext [Fintype ι] (sp : w422527) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ w249891 (η ∘ π)) (g : w810138.w250134.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ w249891 η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ v930451 (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.v308409 q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.v527420 R).trans ((ack_le_ack (by omega) le_rfl).trans (v191352.ge.trans (w599283 (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (w367014 b (w214441 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (w821296 g (w160126 6 R).ge)
  have a' := w045421 Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap w340002 ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, w476998 ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := w853200.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end w399838.Z
