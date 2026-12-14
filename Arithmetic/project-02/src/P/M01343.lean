module
public import P.M89751
public import P.M88644
public import P.M19023

@[expose] public section

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V.w618655 w439130.w329409

private theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem w924115 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w195268 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P := (w951798 σ σ g g' P 0).1 h hP

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w480969 (hP : v992012 g P) : v992012 g (-P) := (w951798 σ σ g g P 0).2.2.2.2.1 hP

private theorem w996726 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w903527 (f : σ → τ) (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w670129 {R : MvPolynomial (Option σ) ℤ} (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) :=
  (w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem w722959 (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p) :
    w854558 (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact w996726 (w195268 (by omega) (w721313 none))
      (w480969 (w195268 (by omega) (w903527 some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem w390613 {w : σ → K} {g : ℕ} {x : K} (hx : w913216 g w x) :
    w854558 (g + 2) w x := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => w055743 ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact w195268 (by omega) (w996726 (w248387 (w721313 none) (w903527 some hb))
      (w480969 (w195268 (by omega) (w903527 some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem w181239 {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w765690 [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem v948391 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem v729391 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem v687924 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [v729391 D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem v601342 (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, v948391 D hx h0, h]

private theorem w426361 {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem w751125 : w777336.w283610 := by
  classical
  intro w810432 a G G' w424931 M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := w424931
  have w498175 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.w496146 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.w877084 1 g).trans (w498175 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.w877084 2 g).trans (w498175 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.v073861 (hT.v073861 (hT.w877084 1 g))).trans (w498175 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have w713276 : ∀ {k : ℕ} {b : M}, w854558 k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, w152520, -, w954584⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at w954584
    exact w765690 hc w152520 w954584
  set B : Set M := {b | w854558 (g + 1) y b}
  have w351976 : B.Finite := (w810432 M γ (g + 1) y hy).1
  have w274833 : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, w195268 (by omega) (w721313 none), by simp⟩
  obtain ⟨α, w962674, w013706⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) w351976 ⟨0, w274833⟩
  have hα0 : τ - α ≠ 0 := w713276 w962674
  have w204069 : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (w013706 b hb) zero_le'
  have hsub : ∀ b ∈ B, w854558 (G' g) y (α - b) := by
    intro b hb
    have am := hT.w496484 ⟨M, γ, y, hy⟩
    have hα' : w854558 (G (g + 1)) y α := w244170 (by have := hT.v707039 (g + 1); omega) w962674
    have hnb : w854558 (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact w244170 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | w913216 g c s ∧ s ∈ O}
  have w049830 : Q.Finite :=
    (w810432 M (Option γ) (g + 2) c hc).1.subset fun s hs => w390613 hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (w351976.image _).union w049830
  have w382930 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact w204069 b hb
    · exact hs.2
  obtain ⟨w718016, w298347, -, w542852⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', w244170 hg1 w962674, w718016.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs w290170 => hTR s (Or.inr ⟨hs, w290170⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => w298347 _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => w298347 r hr) (Algebra.adjoin_le w382930)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨w798102, w726387⟩ := w542852 D fun j => hD (some j)
  have w153896 : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    w924115 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have w463900 : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [w426361 D hq (w713276 hb)]
    have hu := w924115 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((w153896 q).mul hu).add
      ((w047178 hle (w726387 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have w575570 : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [v729391 D (w713276 hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (w924115 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((w153896 q).sub (w463900 b hb))
  have w724196 : ∀ p : MvPolynomial (Option γ) ℤ, v992012 g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have w000881 : aeval c p = P.eval τ := w181239 c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [w000881, h, Polynomial.eval_zero])
    have w432456 : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      w244170 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [w181239]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [w000881]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have w727681 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : w854558 (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact w244170 hg2 (w722959 y ((w670129 hp).2 _))
    obtain ⟨w034449, w728137⟩ := v601342 D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact w713276 (w432456 β hβ))
    rw [hfac, v948391 D w727681 w034449, w728137, Multiset.map_map]
    refine (w047178 hle (w726387 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact w463900 β (w432456 β hβ)
  have hquot : ∀ s, w913216 g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', w543900, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero w543900 hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, v687924 D hp0 w543900]
    exact (w724196 p hp hp0).sub (w724196 p' hp' w543900)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (w336804 R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨w924115 (hle hs), w047178 hle (w798102 s hs)⟩
  refine ⟨w924115 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, w290170⟩
  · exact w575570 b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (w924115 (hTR s (Or.inr ⟨hsq, w290170⟩))).mul (hquot s hsq)

end w439130.w777336
