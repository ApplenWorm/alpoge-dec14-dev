import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial w439130.V.w618655 w374723

private theorem w622386 {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem w126999 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem w799702 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem w819350 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := w799702 hG (G^[k] b)
    omega

private theorem w533111 (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w549556 : w796395 := by
  intro w432456 G G' hlift hsize hgen w107972 s n X F E _ _ _ _ z v w257393 w505940 hint
  obtain ⟨w926297, hG'⟩ := hlift
  obtain ⟨hnS, w268580, r, w, w887369, w731111, hadj⟩ := w257393
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → w854558 g X.τ x → w854558 g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (w951798 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have w630204 : ∀ {e : ℕ}, e ≤ G' s → X.w597018 z e := fun he f hf => w505940 f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := w799702 w926297 s
  have w535100 : 2 * (2 * a + 1) ≤ G a := (w533111 a).trans (w926297.2 a)
  have w394784 : G (G (G a)) ≤ G' s := by
    have h := w819350 w926297 s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have w626430 : G (G (2 * (2 * a + 1))) ≤ G' s := (w926297.1 (w926297.1 w535100)).trans w394784
  have w292498 : G a ≤ G' s := (w926297.1 ((by have := w799702 w926297 a; omega : a ≤ G a).trans
    (by have := w799702 w926297 (G a); omega))).trans w394784
  set S := G (2 * (2 * a + 1)) with hS
  have w903318 : S ≤ G' s := (by have := w799702 w926297 S; omega : S ≤ G S).trans w626430
  have haS : a ≤ S := by have := w799702 w926297 (2 * (2 * a + 1)); omega
  let B : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, w854558 2 X.τ (X.τ l) := by
    intro l
    have hL := w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), v992012 g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨w939007, w395006, w040182, hyg⟩, w703229, w336925⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, w887369.1, w, w887369.2, w731111⟩
  choose b hb using fun l => RingHom.mem_range.mp (w268580 l)
  obtain ⟨-, hinv, w947525⟩ := w107972 S n X E z (by omega) (w630204 w626430)
  have w240606 : ∀ o, w854558 S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS w336925
    · exact mono (by omega) (hτ l)
  obtain ⟨w724196, w005232⟩ := w947525 (Option (Fin n)) (fun o => o.elim y X.τ) w240606
  obtain ⟨w782601, -⟩ := w947525 (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have w486369 : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← w622386, ← w622386, (w724196 Q).1, w486369]
  have w333658 : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [w267866.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have w511750 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have w852385 : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [w126999, w511750]
  have w885552 : v992012 (2 * a + 1) R :=
    (w951798 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (w511750 ▸ w703229)
  have w710516 : v992012 (2 * (2 * a + 1)) (pderiv none R) :=
    (w951798 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 w885552 none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      w492717 X.τ y W.derivative := by
    rw [w622386, w852385]; rfl
  have w687276 : ∀ o, w854558 (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) w336925
    · exact mono (by omega) (hτ l)
  have w317364 : w854558 S X.τ (w492717 X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ w687276
      ⟨pderiv none R, 1, w710516, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have w966006 : w854558 S X.τ (w492717 X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ w687276
      ⟨1, pderiv none R, hB1 _ _, w710516, by rw [hd]; exact w040182, by rw [hd, mul_inv_cancel₀ w040182, map_one]⟩
  obtain ⟨w724311, w088810⟩ := hinv _ w040182 w317364
  have w624778 : v (z.val (w492717 X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono w903318 w317364)
    have h2 := hint _ (mono w903318 w966006)
    rw [w088810, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr w724311)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have w843468 : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [w843468, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : w854558 (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, w703229.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono w292498 hc)
      simpa [(w782601 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← w511750, ← hspec R, w511750]
    exact (congrArg z.val w395006).trans w333658
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← w852385, ← hspec, w852385]
    exact w624778
  have w169624 : w741585 F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have w939350 := w432456 F E v ∅ (z.val y) _ w169624 (w939007.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at w939350
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := w005232 (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (w887369.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact w939350 x (htop ▸ trivial)

end w439130.w705092.Cone
