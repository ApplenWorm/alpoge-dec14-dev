module
public import P.M60914
public import P.M60015

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w238577
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)
open w439130.v262029.w988133.v645707.w238577.w534390 w439130.v262029.w988133.v645707.w238577.v656840 w439130.v262029.w988133.v645707.w238577.w597018

section w817985
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (w292559 : γ → k)

def w751466 (w614456 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (w743162 𝒮 w292559 w614456 I l) fun I' => w788420 𝒮 w292559 * w866497 𝒮 w292559 I'

def w400341 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := w788420 𝒮 w292559 * w866497 𝒮 w292559 I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w468602 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (v779970 t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, v779970]
    | some i => simp [optionEquivLeft_X_some, v779970]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w304536 (ϑ : w286863 k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (v779970 w922381 ϑ) p := by
  have w428092 : algebraMap (MvPolynomial (Fin s) k) (w286863 k s) = (aeval w922381).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [w922381])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (w286863 k s)]
  rw [Polynomial.aeval_def, w428092, w468602]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w441135 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst w292559 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (w292559 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (w292559 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (w292559 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (w292559 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w656351 : (optionEquivLeft k (Fin s) (subst w292559 𝒮.W)).Monic := by
  rw [w441135]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w771269 : (optionEquivLeft k (Fin s) (subst w292559 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [w441135]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w109100 : AlgebraicIndependent k (w922381 : Fin s → w286863 k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (w286863 k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (w286863 k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (w286863 k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (w286863 k s)) ∘ X = w922381 := by
    funext i
    simp [w922381]
  rwa [he] at h

theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ w522146 a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem w909809 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (g : ℕ) : g * G (w522146 a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (w010388 hF _).1
  have h1 : w522146 a g ≤ G g := hF.2 g
  have h2 : G (w522146 a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (w010388 hF g).1.trans (w010388 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (w010388 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (w522146 a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem w889084 {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w575448 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end w817985

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (w292559 : γ → k)

theorem w691002 {a : ℕ} {G : ℕ → ℕ} (w498103 : w159231 a G) (hLog : w850248.w791401)
    (w241891 : w850248.w248227) (w251088 : w850248.w469660) (w335059 : w564701)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.v074912 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : w286863 k s)
    (hW : aeval (v779970 w922381 ϑ) (subst w292559 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (w522146 a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (w522146 a g)) ∧
      q.eval₂ (aeval fun i => aeval (v779970 w922381 ϑ) (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l (some i)) /
          aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I)).toRingHom
        (aeval (v779970 w922381 ϑ) (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l none) /
          aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I)) = 0 := by
  set pt := v779970 w922381 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → w286863 k s :=
    fun o => aeval pt (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l o) / aeval pt (w400341 𝒮 w292559 I) with hf
  have hsa : s ≤ a := by omega
  have w547309 : subst w292559 𝒮.W ≠ 0 := by
    intro h0
    have := (w656351 𝒮 w292559).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have w795580 := fun I' => w735578 𝒮 w292559 hg hs ha (fun x => D (w292559 x)) I' l
  have hP : aeval pt (w788420 𝒮 w292559) ≠ 0 := by
    intro h0; apply hd; simp [w400341, h0]
  have hnum : ∀ o, (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l o).totalDegree ≤ w522146 a g ∧
      aeval pt (w400341 𝒮 w292559 I) * f o = aeval pt (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (w795580 I).2.2
    | some I' => exact (w795580 I').2.1
  have w502249 : (f ∘ some) = fun I' => aeval pt (w866497 𝒮 w292559 I') / aeval pt (w866497 𝒮 w292559 I) := by
    funext I'
    simp only [Function.comp, hf, w751466, w400341, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := w499706 𝒮 w292559 hLog w241891 w251088 w335059 hfg D ϑ hW I hd l
  obtain ⟨q, hq, w146431, hqc, w221290⟩ := w498103 (w522146 a g) s k (w286863 k s) (Fin s → σ ⊕ Fin r) pt (subst w292559 𝒮.W)
    (w400341 𝒮 w292559 I) (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l) f hsa w547309 (w795580 I).1 hW (w795580 I).2.1 hd hnum
    (w109100 (k := k)) (by rw [w502249]; exact hint)
  exact ⟨q, hq, w146431, hqc, w221290⟩

theorem w845965 {a : ℕ} {G G' : ℕ → ℕ} (w878374 : v155653 a G G') (w498103 : w159231 a G)
    (hLog : w850248.w791401) (w241891 : w850248.w248227) (w251088 : w850248.w469660)
    (w335059 : w564701) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.v074912 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : w286863 k s,
        aeval (v779970 w922381 ϑ) (subst w292559 𝒮.W) = 0 → aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (v779970 w922381 ϑ) (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l (some i)) /
            aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I)).toRingHom
          (aeval (v779970 w922381 ϑ) (w751466 𝒮 w292559 (fun x => D (w292559 x)) I l none) /
            aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I)) = 0 := by
  classical
  set w514300 := optionEquivLeft k (Fin s) (subst w292559 𝒮.W)
  set roots := (w514300.map (algebraMap (MvPolynomial (Fin s) k) (w286863 k s))).roots.toFinset
  have w713276 : w514300.map (algebraMap (MvPolynomial (Fin s) k) (w286863 k s)) ≠ 0 :=
    ((w656351 𝒮 w292559).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (v779970 w922381 ϑ) (subst w292559 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots w713276, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, w304536]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((w771269 𝒮 w292559).trans hg.2.1.1)))
  let good : w286863 k s → Prop := fun ϑ =>
    aeval (v779970 w922381 ϑ) (subst w292559 𝒮.W) = 0 ∧ aeval (v779970 w922381 ϑ) (w400341 𝒮 w292559 I) ≠ 0
  let w942314 : w286863 k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (w691002 𝒮 w292559 w498103 hLog w241891 w251088 w335059 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (w942314 ϑ).Monic ∧ (w942314 ϑ).natDegree ≤ G (w522146 a g) ∧
      ∀ n, ((w942314 ϑ).coeff n).totalDegree ≤ G (w522146 a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (w691002 𝒮 w292559 w498103 hLog w241891 w251088 w335059 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [w942314, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [w942314, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, w942314 ϑ
  have w686030 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (w522146 a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (w909809 w878374 g)
  have w054387 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have w221961 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (w843712 roots w942314 (fun _ => G (w522146 a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨w544475, w398051⟩ := w204629 w686030 w054387
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), w544475, w398051,
    w556047 w221961 _, fun ϑ hW hd => ?_⟩
  have w926297 : good ϑ := ⟨hW, hd⟩
  have w432456 : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero w432456 ?_) _
  have := Classical.choose_spec
    (w691002 𝒮 w292559 w498103 hLog w241891 w251088 w335059 hfg D hg hs ha ϑ w926297.1 I w926297.2 l)
  simp only [w942314, dite_eq_left w926297]
  exact this.2.2.2

end Relation

end w439130.v262029.w988133.v645707.w238577

namespace w439130.v262029.w988133.v645707
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w238577
open w439130.v262029.w988133.v645707.w238577.w534390 w439130.v262029.w988133.v645707.w238577.v656840 w439130.v262029.w988133.v645707.w238577.w597018

theorem w313031 : w715780 := by
  intro hLog w241891 w251088 w335059 w155938 a G G' w878374 w498103 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set w292559 : γ → κ := fun x => ⟨c x, hc x⟩ with w960916
  set w614456 : γ → κ := fun x => D (w292559 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := w575448 hκ
  choose Q w544475 w398051 w894379 hQe using
    fun I l => w845965 𝒮 w292559 w878374 w498103 hLog w241891 w251088 w335059 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (w889084 _ _).trans (w894379 I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y w159613 v w573381 l
  have he : ∀ h, w930919 c' t ϑ h = aeval (v779970 t ϑ) (subst w292559 h) := fun h => w836320 w292559 t ϑ h
  have hB : w930919 c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [w156643.v724479, h0])
  have hA : ∀ l', w930919 c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [w156643.v724479, h0])
  have hP : aeval (v779970 t ϑ) (w788420 𝒮 w292559) ≠ 0 := by
    simp only [w788420, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have w346771 : ∀ I', 𝒮.v015178 c' t ϑ I' * aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ s = aeval (v779970 t ϑ) (w866497 𝒮 w292559 I') :=
    fun I' => w819072 𝒮 w292559 t ϑ hP I'
  have hμ : aeval (v779970 t ϑ) (w866497 𝒮 w292559 I) ≠ 0 := by
    rw [← w346771 I]
    exact mul_ne_zero w159613 (pow_ne_zero _ hP)
  have hd : aeval (v779970 t ϑ) (w400341 𝒮 w292559 I) ≠ 0 := by
    simp only [w400341, map_mul]
    exact mul_ne_zero hP hμ
  have w013595 : v l = aeval (v779970 t ϑ) (w751466 𝒮 w292559 w614456 I l none) / aeval (v779970 t ϑ) (w400341 𝒮 w292559 I) :=
    eq_div_of_mul_eq hd (w596371 𝒮 w292559 t ϑ w614456 hP I y w573381 l)
  have w502249 : (fun I' => 𝒮.v015178 c' t ϑ I' / 𝒮.v015178 c' t ϑ I) =
      fun I' => aeval (v779970 t ϑ) (w751466 𝒮 w292559 w614456 I l (some I')) / aeval (v779970 t ϑ) (w400341 𝒮 w292559 I) := by
    funext I'
    simp only [w751466, w400341, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← w346771 I', ← w346771 I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := w400341 𝒮 w292559 I * w149695 (Q I l) (G' g) (G' g) (w751466 𝒮 w292559 w614456 I l) (w400341 𝒮 w292559 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst w292559 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [w304536] at hθ ⊢
    by_cases h0 : aeval (v779970 w922381 θ) (w400341 𝒮 w292559 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, w863307 _ (Q I l) _ _ (w398051 I l).le (w894379 I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := w155938 κ s _ _ (w656351 𝒮 w292559) hgen S' t ϑ
    (by rw [w468602, ← he]; exact hreg.1)
  rw [w468602, hF, map_mul, w863307 _ (Q I l) _ _ (w398051 I l).le (w894379 I l) _ _ hd] at hspec
  have w579418 := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [w850505 _ (w544475 I l) (w398051 I l), ← w502249, ← w013595] at w579418
  simpa [MvPolynomial.aeval_map_algebraMap] using w579418

end w439130.v262029.w988133.v645707
