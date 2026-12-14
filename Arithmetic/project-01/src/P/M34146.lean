import P.M41489
import P.M87227
import P.M95635
import P.M43479
import P.M30739
import P.M89954
set_option autoImplicit false

namespace w858682.w622174
end w858682.w622174
namespace w438756.w622174
open w858682 w858682.w622174
variable [v139598]
open MvPolynomial w955610 E291425 w456828 w439130.V.w618655 w439130.v734797 w438756.M Sum
open w740347 (w387038)
open w456828.C (w676138)
open w456828.B.Z (w468006 w236634 w034423 w747348 w053666 w925887)
open Fintype (card)
attribute [local irreducible] w456828.w731930
variable {M κ δ k G : ℕ} {D : w886607 M κ δ}
theorem w559300 {K B : Type} [Field K] [CommRing B] [Algebra K B] (z : Fin (κ + 2) → B) (h : z 0 = 1) (P : w387038 (κ + 1) K) :
    aeval (fun i : Fin (κ + 1) => z i.succ) (w117276 P) = aeval z P := by
  rw [w117276, aeval_bind₁]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [h]) fun i => by simp))
theorem v956908 (fr : w438756.M.w846000) (o : D.v364617 k G) {τ : Type} [Fintype τ] (i : Fin (M + 1)) (f : τ → Fin (M + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (Y : ι → MvPolynomial ((w687479 ⊕ τ) ⊕ Fin (M + 2)) ℤ), (∀ l, v992012 ((k + 2) ^ (M + 3)) (Y l)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (a : τ → Ω), w721449 Y (Sum.elim (algebraMap w687479 Ω) a) ↔
        ∃ z : Fin (M + 1) → Ω, (∀ P ∈ D.I, aeval z P = 0) ∧ z i = 1 ∧ z ∘ f = a := by
  obtain ⟨s, s1, s2⟩ := v036057 (I := D.I) (S := {P | P ∈ D.I ∧ P.totalDegree ≤ k}) fun x h => o.cut x fun P a b => h P ⟨a, b⟩
  choose u hu using fun P : s => (fr w687479 M k).2.2.1 P (s1 P.2).2
  choose R r1 r2 using fun P : s => w456828.C.w193593.v132842.w676138 (γ := w687479 ⊕ τ) (inl ∘ u P)
  have t : 2 ≤ (k + 2) ^ (M + 3) := le_add_self.trans (Nat.le_self_pow (by omega) _)
  refine ⟨s ⊕ Option (Option τ), inferInstance, Sum.elim (fun P => rename Sum.swap (R P)) fun o => o.elim (X (inr 0) - 1) fun o =>
    o.elim (X (inr i.succ) - 1) fun t => X (inr (f t).succ) - X (inl (inr t)), ?_, fun Ω _ _ a => ?_⟩
  · rintro (P | _ | _ | j)
    exacts [w925887 (r1 P) _, w236634 (w053666 (w034423 _) w747348) t, w236634 (w053666 (w034423 _) w747348) t, w236634 (w053666 (w034423 _) (w034423 _)) t]
  have e : ∀ (z : Fin (M + 2) → Ω) (P : s), z 0 = 1 → aeval (Sum.elim (Sum.elim (algebraMap w687479 Ω) a) z) (rename Sum.swap (R P)) =
      aeval (fun i : Fin (M + 1) => z i.succ) P.1 := fun z P h => by
    have := congrArg (eval z) ((((fr w687479 (M + 1) k).1 (u P)).2 Ω (algebraMap w687479 Ω)).trans (r2 P Ω (Sum.elim (algebraMap w687479 Ω) a)))
    rw [eval_map, ← aeval_def, w468006] at this
    rw [← hu P, w559300 z h, this, aeval_rename]
    exact congrArg (aeval · _) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩))
  constructor
  · rintro ⟨z, h⟩
    have h0 : z 0 = 1 := by simpa [sub_eq_zero] using h (inr none)
    exact ⟨fun i => z i.succ, s2 Ω _ fun P m => (e z ⟨P, m⟩ h0).symm.trans (h (inl ⟨P, m⟩)),
      by simpa [sub_eq_zero] using h (inr (some none)), funext fun t => by simpa [sub_eq_zero] using h (inr (some (some t)))⟩
  · rintro ⟨z, h, h1, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rintro (P | _ | _ | j)
    · exact (e _ P rfl).trans (h _ (s1 P.2).1)
    all_goals simp [h1]

theorem v424036 (fr : w438756.M.w846000) : v508713 := fun M κ δ D k G o => by
  obtain ⟨L, _, _, _, ξ, hξ⟩ := w955610.D.v779970 D.prime
  have m : ∀ P, aeval ξ P = 0 ↔ P ∈ D.I := fun P => hξ ▸ Iff.rfl
  obtain ⟨e, he⟩ := (v469795 (B := L) D.prime D.hom D.dim).1
  have x0 : ξ (e 0) ≠ 0 := fun z => X_ne_zero 0 (he _ ((m _).1 (by rw [rename_X, aeval_X, z])))
  obtain ⟨x, x1, hx⟩ : ∃ x : Fin (M + 1) → L, x (e 0) = 1 ∧ ∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I) :=
    ⟨(ξ (e 0))⁻¹ • ξ, inv_mul_cancel₀ x0, fun P n h => by rw [v563462 h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero x0)), m]⟩
  have l := o.le
  have t := D.two
  have c := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, Fintype.card_fin] at c
  have a : ∀ {b}, b ≤ k + 3 → Le 0 (T 0 k) b := fun h => .v570375 (h.trans ((Nat.add_le_add_left (by norm_num) k).trans (w765902 0 _)))
  refine ⟨L, inferInstance, inferInstance, x, e, hx, he, x1, algebraicIndependent_iff.2 fun P h => ?_, ?_, fun i => ?_⟩
  · obtain ⟨Q, w087246, w105579⟩ := w575453 (rename Fin.succ P) 0
    have := w105579 _ (Fin.cons 1 X : Fin (κ + 1) → MvPolynomial (Fin κ) w687479) rfl
    rw [he Q ((hx _ _ w087246.rename_isHomogeneous).1 (by rw [aeval_rename, w105579 L _ x1, aeval_rename]; exact h)), map_zero, aeval_rename] at this
    exact (aeval_X_left_apply P).symm.trans this.symm
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact w560616 1 0 ((a (by omega)).add (a (by omega)))
  obtain ⟨ι, _, Y, w223984, y2⟩ := v956908 fr o (e 0) fun t : Option (Fin κ) => t.elim i fun j => e j.succ
  obtain ⟨Ω, _, _, _, b, hb⟩ := w955610.D.v779970 (ι := Option (Fin κ)) (k := w687479) Ideal.isPrime_bot
  have ib : AlgebraicIndependent w687479 b := algebraicIndependent_iff.2 fun P h => hb.le h
  have := w456828.C.w750784 Ω
  have := w456828.C.w750784 L
  obtain ⟨μ, R, r1, r2, w080042, w773159⟩ := w456828.v301926 _ _ ι Ω _ _ Y (Sum.elim (algebraMap w687479 Ω) b) ((Fintype.card_fin _).trans_le
    ((show M + 2 ≤ k + 2 by omega).trans (Nat.le_self_pow (n := M + 3) (by omega) _))) w223984
  have v : ∀ (F : Type) [Field F] [Algebra w687479 F] (w : Option (Fin κ) → F) (r : MvPolynomial (w687479 ⊕ Option (Fin κ)) ℤ),
      aeval w (aeval (Sum.elim C X) r : MvPolynomial (Option (Fin κ)) w687479) = aeval (Sum.elim (algebraMap w687479 F) w) r := fun F _ _ w r =>
    (w468006 (aeval w : MvPolynomial (Option (Fin κ)) w687479 →ₐ[w687479] F).toRingHom _ r).trans
      (congrArg (aeval · r) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩)))
  have dg := w905777 (R := ℤ) (K := w687479) (τ := Option (Fin κ)) (f := Sum.elim C X) (fun r => by
    rw [eq_intCast, ← map_intCast (C : w687479 →+* MvPolynomial (Option (Fin κ)) w687479), totalDegree_C]) (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩) μ
  refine ⟨aeval (Sum.elim C X) μ, fun z => r2 (by rw [← v, z, map_zero]), dg.trans
      ((r1.1.trans (Nat.sub_le _ _)).trans (w560616 7 0 (w456828.C.w125260 (((a (by omega)).pow (a (by omega))).add (.v458496 (by norm_num)))))),
    by_contra fun n => ?_⟩
  obtain ⟨z, w617143, w020316, w209388⟩ := (y2 Ω b).1 ((w773159 L _ (fun z => n ((v L _ μ).trans z)) fun r q => by
    rw [← v, ib.eq_zero_of_aeval_eq_zero _ ((v Ω b r).trans (w080042 r q).2), map_zero]).1 ((y2 L _).2 ⟨x, fun P h => by
      rw [← sum_homogeneousComponent P, map_sum]
      exact Finset.sum_eq_zero fun d _ => (hx _ _ (homogeneousComponent_isHomogeneous d P)).2 (D.hom P h d), x1,
        funext fun t => by cases t <;> rfl⟩))
  exact (v469795 D.prime D.hom D.dim).2 (fun t => t.elim (e 0) fun t => t.elim i fun j => e j.succ) z w617143 w020316 (w209388 ▸ ib)

theorem rel (al : w858682.w655437) {L σ : Type} [Field L] [Algebra w687479 L] [Fintype σ] {x : σ → L} {y : Fin κ → L} {g : ℕ} (h : w821864 w687479 g y x) :
    ∃ P : MvPolynomial (Option (σ ⊕ Fin κ)) w687479, P ≠ 0 ∧ P.totalDegree ≤ T 8 (3 * g + 2) ∧
      aeval (fun o : Option (σ ⊕ Fin κ) => o.elim (∑ j, X j * C (x j)) (Sum.elim X (C ∘ y)) : _ → MvPolynomial σ L) P = 0 := by
  obtain ⟨F, _, _, φ, j⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F) (φ : MvPolynomial σ L →ₐ[w687479] F), Function.Injective φ :=
    ⟨FractionRing (MvPolynomial σ L), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  have c := h.2.1
  obtain ⟨P, p1, p2, w042049⟩ := (al w687479 F (σ ⊕ Fin κ) (σ ⊕ σ) (3 * g + 2) (φ ∘ Sum.elim X (C ∘ y)) (φ ∘ Sum.elim X (C ∘ x))
    ⟨(h.1.sumElim_comp (algebraicIndependent_X σ L)).map' j, by rw [Fintype.card_sum, Fintype.card_sum]; omega, by
      rintro (t | t)
      · exact ⟨X none - X (some (inl t)), X_injective.ne (Option.some_ne_none _).symm ∘ sub_eq_zero.1, (totalDegree_sub _ _).trans (by simp), by simp⟩
      · obtain ⟨Q, w087246, w105579, w358612⟩ := h.2.2 t
        refine ⟨rename (Option.map inr) Q, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective inr_injective))).2 w087246,
          (totalDegree_rename_le _ _).trans (by omega), ?_⟩
        have := congrArg (φ.comp (IsScalarTower.toAlgHom w687479 L _)) w358612
        rw [← AlgHom.comp_apply, comp_aeval, map_zero] at this
        rw [aeval_rename, ← this]
        exact congrArg (aeval · Q) (funext fun o => by cases o <;> rfl)⟩).1
    (Polynomial.X - Polynomial.C (∑ t, X (inl t) * X (inr t))) (φ (∑ j, X j * C (x j))) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
      any_goals simp
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp)))
    ((Polynomial.monic_X_sub_C _).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; simp)
  refine ⟨P, p1, p2, j ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval, map_zero, ← w042049]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)

theorem v477196 (gp : v508713) (al : w858682.w655437) (w902116 : w438756.M.w802107) (fr : w438756.M.w846000) : w410146 := fun M κ δ D k G o => by
  obtain ⟨L, _, _, x, e, hx, he, x1, w331580⟩ := gp M κ δ D k G o
  obtain ⟨P, p1, p2, w042049⟩ := rel al w331580
  replace p2 : P.totalDegree ≤ T 20 k := p2.trans (w938509 (w560616 2 9 (((Le.v458496 (by norm_num)).mul (.v570375 le_rfl)).add (.v458496 (by norm_num))) le_rfl))
  refine ⟨_, le_rfl, e, ?_⟩
  generalize T 20 k = d at p2
  obtain ⟨n, χ, A, c, w, ⟨w579066, w247127⟩, n1, c1, c2, w915672, c0, hA⟩ := v418731 x w331580.1 p1 p2 rfl (fun _ => rfl) (fun _ => rfl) w042049
  have w507647 : AlgebraicIndependent w687479 fun j : Fin κ => w j.succ := (funext w247127).symm ▸ w331580.1
  obtain ⟨u, rfl⟩ := (fr w687479 κ d).2.2.1 χ c2
  choose a ha using fun i => (fr w687479 κ d).2.2.1 (A i) (hA i).1
  obtain ⟨α, a1, a2⟩ := w338920 (v := w) (Fin.succ_injective κ) w507647 (s := 0) (fun t h => Fin.exists_succ_eq.2 h) c1.ne_zero w915672
  obtain ⟨μ, m1, w066881⟩ := ((fr w687479 κ d).2.2.2 u).2.2 α a1
  have v : ∀ R, aeval x (v424999 e (fun i => (n i : w687479)) R) = aeval w (w117276 R) := fun R => by
    rw [v424999, w117276, aeval_bind₁, aeval_bind₁]
    exact congrArg (aeval · R) (funext (Fin.cases (by simp [x1]) (Fin.cases (by simp [w579066]) fun j => by simp [w247127])))
  have s : (∑ i, C (n i : w687479) * X i : w387038 M w687479).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  have h : ∀ {R : w387038 (κ + 1) w687479} {m}, R.IsHomogeneous m → (v424999 e (fun i => (n i : w687479)) R).IsHomogeneous (1 * m) := fun r =>
    r.aeval _ (Fin.cases (isHomogeneous_X _ (e 0)) (Fin.cases s fun j => isHomogeneous_X _ (e j.succ)))
  have f := fun i => h ((fr w687479 (κ + 1) d).1 (a i)).1
  refine ⟨n, u, a, μ, n1, ⟨he, c1, fun R m r => ?_, fun i => (hx _ _ (((f i).mul (isHomogeneous_X _ _)).sub ((f _).mul (isHomogeneous_X _ _)))).1 ?_,
    fun z => c0 ?_⟩, m1, (w066881 0).symm.trans_ne a2, ?_⟩
  · rw [← hx _ _ (h r), v]
    exact ⟨w902116 w687479 L κ _ w c1 w507647 w915672 _, fun ⟨q, b⟩ => by rw [b, map_mul, w915672, zero_mul]⟩
  · rw [map_sub, map_mul, map_mul, v, v, ha, ha, (hA _).2, (hA _).2, aeval_X, aeval_X]; ring
  · rwa [← hx _ _ (f _), v, ha, (hA _).2, x1, one_mul] at z
  · rw [← ((fr w687479 κ d).2.2.2 u).2.1 μ m1, show Finsupp.equivFunOnFinite.symm _ = α from Finsupp.ext fun i => (w066881 i).symm]
    exact mem_support_iff.1 a1
end w438756.w622174
