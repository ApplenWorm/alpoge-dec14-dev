import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Module w439130.V.w618655

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w211533 {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : w536890 g t) : w536890 g' t := by
  obtain ⟨H, h0, hb, w573381⟩ := ht
  exact ⟨H, h0, w586498 h hb, w573381⟩

private theorem w968506 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

private theorem w962402 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem w803655 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : w854558 g y x) : w854558 g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, w573381⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, w962402, w573381, map_zero]

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 i

private theorem w766518 {σ : Type} (i : σ) (k : ℕ) : v992012 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (w721313 i) k

private theorem w770658 {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : w854558 g y (x ^ k)) : w854558 (g + g * k) y x := by
  obtain ⟨H, h0, hb, w573381⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (w951798 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using w766518 (σ := Option σ) none k
    · exact w586498 hk (w721313 _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert w573381 using 3
    funext o
    cases o <;> simp [f]

private theorem w799702 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem w220548 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((w799702 hG _).trans' (by omega))

private theorem w499395 {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (w220548 hL.1 hi le_rfl)).trans (hL.2 b)

private theorem w793092 {σ : Type} (i : σ) : v992012 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (w951798 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (w721313 i)
    ((w951798 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem w568469 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : w854558 g y 0 := by
  refine ⟨X none, fun h => ?_, w586498 hg (w721313 none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem w354289 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : w854558 g y 1 := by
  refine ⟨X none - 1, fun h => ?_, w586498 hg (w793092 none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem w419346 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have w217862 : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have w795580 : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero w795580
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p w217862
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace w523590
variable {G : ℕ → ℕ} {n : ℕ} (X : w523590 n)

private theorem w394141 {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : w854558 g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact w586498 hg ((w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (w721313 _) ((w951798 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (w721313 _)))

private theorem w368924 (hV : w189488 G) {E : Type} [Field E] (z : w267866 X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.w597018 z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, w854558 S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : v992012 S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem w026835 (hV : w189488 G) {E : Type} [Field E] (z : w267866 X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (w413779 : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.w597018 z (G S)) (hL : X.v113175 z.val S) : X.v113175 z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, w538380⟩ := hL L ρ y (w968506 w413779 hy)
  refine ⟨a, ?_, w538380⟩
  obtain ⟨H, w152520, w954584, w471291⟩ := hy
  refine ⟨H, w152520, w954584, ?_⟩
  have hw : ∀ o : Option (Fin n), w854558 S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.w394141 h2 _
  refine X.w368924 hV z hnS hgen _ hw H (w586498 w413779 w954584) ?_
  apply ρ.injective
  rw [← w962402, map_zero, ← w471291]
  congr 2
  funext o; cases o
  · exact w538380
  · rfl

end w523590

namespace System
variable (Q : System)

private theorem w374736 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem w843211 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.w884527 (ρ ∘ y)) : Q.w884527 y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← w962402, h1, map_zero]
  · rw [w962402, h0, map_zero]

private theorem w666759 {s s' : ℕ} (h : s ≤ s') (hs : Q.v074912 s) : Q.v074912 s' :=
  ⟨hs.1.trans h, fun i => ⟨w586498 h (hs.2 i).1, fun S => ⟨w586498 h ((hs.2 i).2 S).1,
    w586498 h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem w523590.w175912 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.w597018 z e) : X.w597018 z e' :=
  fun f hf => hz f (w968506 h hf)

theorem w025316 : w029952 := by
  intro w335322 G G' hL _ hV w927910 w542232 s e n Q F _ _ x p₀ T hQs w928854 hx hwt hx0 hns w671154 w647923 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, w084644, w694793⟩ := w542232 (G s)
  have hsG : s + 2 ≤ G s := w799702 hG s
  have hW : 0 < Q.W := w928854.weights.1
  have w217322 : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have w715009 : s₁ ≤ G^[2] s := w084644
  have w582542 : s₁ ≤ G^[3] e := w715009.trans (w220548 hG (i := 2) (j := 3) (by norm_num) w671154)
  have w340996 : G s₁ ≤ G^[3] s := hG.1 w084644
  have w067321 : G s₁ ≤ G^[3] e := w340996.trans (w220548 hG le_rfl w671154)
  have w123100 : G s₁ ≤ G' s := w499395 hL w340996 (by norm_num)
  have w528516 : s₁ ≤ G' s := w499395 hL w715009 (by norm_num)
  have w931617 : ¬ w536890 (G (G^[3] e)) t := fun h =>
    w647923 (w211533 (w499395 hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, w900837, hrank, w960237, w319278, hτ, w745076, w096062⟩ :=
    w927910 s₁ (G^[3] e) n F t (by omega) w582542 w931617
  have := w900837
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := w419346 F E (x p₀) hw₀
  have w299240 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have w221587 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact w299240 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.v563462 ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨w108585, w769165, -⟩ := w335322 Q F E₁ (algebraMap F E₁) x ν⁻¹ w928854 hx (inv_ne_zero w221587)
  have w575443 : x₁ p₀ = 1 := by
    simp only [hx₁, System.v563462, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ w299240]
  have w238426 : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, w575443, one_pow]
    rw [← w769165 p₀]
    exact h1
  have w655934 : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have w713276 : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at w238426
      exact zero_ne_one w238426
    rw [w769165 p, map_div₀, eq_div_iff w713276]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * w238426
  have w928899 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have w682379 : ∀ p, w854558 (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [w928899]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (w928854.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have w074345 : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have w432456 : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← w655934 p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := w770658 hk (w432456 ▸ w803655 (algebraMap F E₁) (hsize p))
      refine w968506 ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (w928854.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.v563462, h0]
        rw [this]
        exact w568469 (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.v563462, h1, hw0]
        rw [this]
        exact w354289 (by      omega)
  have w566296 : X.w597018 z (G s₁) := w523590.w175912 w067321 w319278
  have w472240 := X.w026835 hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) w566296 w096062
  choose x' w026236 w310572 using fun p => w472240 E₁ (algebraMap E E₁) (x₁ p) (w682379 p)
  have w007569 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext w310572
  have w276842 : Q.w884527 (z.val ∘ x') := Q.w843211 (algebraMap E E₁) _ (by rw [w007569]; exact w108585)
  have w977455 : X.w889322 (G s) x' := ⟨by omega, w026236⟩
  obtain ⟨w462405, w076627, w912741, hcard, hfo, w812938⟩ := w694793 n Q X E z x' (Q.w666759 (by omega) hQs) w928854
    (by omega) w977455 (w523590.w175912 (w220548 hG (i := 2) (j := 3) (by norm_num) w671154) w319278) w745076 w096062 w276842
  have w945463 : ∀ p, w854558 s₁ X.τ (x' p) := fun p => w968506 hs₁.le (w026236 p)
  have w482492 : x' p₀ = 1 := by
    have w573381 : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (w310572 p₀).trans w575443)
    have h := X.w368924 hV z (S := s₁) (by omega) w566296 x' w945463 (MvPolynomial.X p₀ - 1)
      (w586498 (by omega) (w793092 p₀)) (by simp [w573381])
    simpa [sub_eq_zero] using h
  have w327218 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have w106157 : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have w553530 : ∀ i, w854558 s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [w945463 p, X.w394141 (by omega) l]
    have hA : v992012 s A := by
      simp only [A]
      split_ifs
      · exact w586498 (le_trans (Nat.div_le_self _ _) (by omega)) (w766518 _ _)
      · exact (w951798 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : v992012 s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine w586498 (g := s + 1) (by omega) ((w951798 _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (w951798 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (w586498 (by omega) (w721313 _))
    have h := X.w368924 hV z (by omega) w566296 w w553530 _ hPb ?_
    · rw [w106157] at h
      simpa [w, sub_eq_zero] using h
    · rw [w106157]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.w374736, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← w007569]; rfl
      have h2 := congrFun w928899 l
      simp only [Function.comp_apply] at h2
      rw [h1, w655934]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', w900837, hrank.trans w123100, ?_,
    w523590.w175912 (show e ≤ G^[3] e from w220548 hG (i := 0) (by norm_num) le_rfl) w319278, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := w960237
    exact ⟨h1.trans w123100, h2, r, w, ⟨hr.trans w123100, fun i => w968506 w123100 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := w960237
    refine ⟨Q.w666759 (w499395 hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans w123100, w, fun i => w968506 w123100 (hw i), h3⟩,
      ⟨w462405, w076627, hcard.trans (by exact_mod_cast (w499395 hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, w482492⟩,
        fun l => ⟨T l, w327218 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := w812938 w hw
    refine ⟨⟨hr'.trans w528516, fun i => w968506 w528516 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, w968506 w528516 ha, ha'⟩
  · refine ⟨w276842, w912741, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, w221587, ?_⟩
    rw [w007569]
    funext p
    simp only [hx₁, System.v563462, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ w221587, one_zpow, one_mul]

end w439130.w705092.Cone
