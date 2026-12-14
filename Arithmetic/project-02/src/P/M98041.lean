module
public import P.M32997
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065.w828372
open MvPolynomial w439130.V.w618655

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem w745953 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem w819350 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => w424165 hG x) k b'))

theorem w211533 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w450958.w586498 h hb, hz⟩

theorem w968506 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using w450958.w191211 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem w360072 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem w803655 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : w854558 g y x) : w854558 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [w360072, hz, map_zero]

theorem w958761 {K F σ : Type} [Field K] [Field F] (z : v294081 K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (w360072 z.A.subtype t' Q).symm
  have w107972 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [v294081.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, w107972, ← w360072]
  exact congrArg (fun t => aeval t Q) (funext fun i => (w107972 (t' i)).symm)

theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  simpa using (w958761 z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem w738950 {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem w875049 {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem w126999 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem w156778 {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem w610891 {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((w360072 (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end w439130.V.w214750.v879065.w828372

namespace w439130.V.w214750.v879065
open MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828.v879065 w439130.V.w214750.v518328
  w439130.V.w214750.v126221 w439130.V.w214750.v879065.w828372
open Fintype (card)

theorem w403332 : w115899 := by
  intro dual ext lift G G' hGG' w727006 root X g μ F _ _ _ x f hX hf w432456 hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, w890316, -, -, w362630, -, -, -, w912555, -⟩ := w727006
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨w970366, w056385, w146135⟩ := X.mem
  let z₀ : v294081 X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [v294081.val, hy, z₀]
    · simp [v294081.val, hy, z₀]
  have w682047 : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (w970366 k)
      · exact Subfield.subset_closure (w056385 k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have w345838 : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : w991101 (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ w573381 => ?_⟩
    · beta_reduce
      rw [w345838, w610891]
      simpa only [hz₀] using (w432456 i).1
    · funext i
      have h := w573381 i (Finset.notMem_empty i)
      simp only [w345838, w156778, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, w610891, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (w432456 i).2
  obtain ⟨K₁, _, _, x', z, hloc, w027090, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x w056385 w682047 het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have w281825 : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(w027090 y hy).1, (w027090 y hy).2.trans (hz₀ y)⟩
  have w881007 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, w596923 g (W l) := fun l =>
    w450958.w670129 (w450958.w903527 (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have w830181 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [w875049, aeval_rename, w738950]
  have w221907 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← w126999, hpd, w875049, aeval_rename,
      w738950]
  have w472615 : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(w281825 _ (w056385 k)).1, (hx' l).1]
  have w402855 : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(w281825 _ (w056385 k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := w221907 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (w958761 z _ (w472615 l) (pderiv (.inr ()) (f l))).2
    rw [← h1, v767216, w402855] at h2
    exact (w432456 l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have w497904 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (w360072 _ X.w q).symm)
  have w830094 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← w497904, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, w497904, w830181]
      exact w881007 l
  let E₁ : w198150 := @w198150.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have w023248 : ∀ k, w854558 g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => w803655 _ (hws k)
  have w346044 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have w026236 : ∀ l, w854558 (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (w346044.trans (w424165 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (w424165 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (w890316 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ w023248
        ⟨(W l).coeff k, 1, (hW l).2 k, w002415 g, by simp, by simp⟩
    · rw [w830181]
      exact w881007 l
  have w695741 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (w830094 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, w675665, w296089⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have w855606 : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, w675665 a _ (hκ₁ y hy)]) fun b => by
        have := w296089 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : v298554 X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, w363672 := w695741, D := D,
      vertical := fun a y hy => w675665 a _ (hκ₁ y hy), dual := w296089 }
  have hgen : ∀ e ≥ g, w536890 (G' e) (X.z.val ∘ X.y) ∨ w845992 e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun w713276 f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let w193074 : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have w882668 : ω ∘ w193074 = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have w772375 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(w281825 _ (w970366 k)).1, (w281825 _ (w056385 k)).1, (w281825 _ (w146135 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have w296828 : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((w424165 hG e).trans (w424165 hG _))
    have w887369 : E₁.w889322 (G (G e)) ω := by
      refine ⟨w346044.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := w745953 hG e
        have h2 := w424165 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact w968506 hL (w803655 _ (hcs k))
        · exact w968506 hL (w023248 k)
        · exact w968506 hL (w803655 _ (hTs i))
        · exact w968506 (hG.1 (hG.1 he)) (w026236 l)
    obtain ⟨a, b, -, hb, w055743, hab⟩ := w362630 E₁ (G (G e)) _ ω f₁ w887369
      (w968506 ((w424165 hG e).trans (w424165 hG _)) hf₁) (by rw [w296828]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, w954584, hspec⟩ := w912555 E₁ (G (G (G e))) _ ω w193074 b w882668
      (fun i => w968506 (w424165 hG _) (w887369.2.2 i)) hb w055743
    have w217862 : w440010 ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (w958761 z ω w772375 Q).2, hQ, v767216]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply w713276
      have h1 := hspec F (fun i => z.val (ω i)) w217862 (by rw [← (w958761 z ω w772375 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ w193074 = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (w281825 _ (w970366 _)).2
        · exact (w281825 _ (w146135 i)).2
      rw [h2, w360072] at h1
      refine w211533 ?_ ⟨H, hH, w954584, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (w819350 hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (w958761 z ω w772375 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ w055743, one_mul]
      rw [hf]
      exact mul_mem hinv (w958761 z ω w772375 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, w855606, fun l => ⟨?_, (hx' l).2⟩,
    w281825, hgen⟩
  exact w968506 ((w819350 hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (w026236 l)

end w439130.V.w214750.v879065
