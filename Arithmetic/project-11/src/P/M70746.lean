import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.M30371

noncomputable section
namespace w403962.w820376.v469580
open w357961 w357961.w560388.w846893

def w916082 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : w300491 p ι S) (Z : φ → w300491 p ζ S)
    (β : φ → WittVector p S) : w300491 p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem w763967 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem w377777 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (w002467 c x P) =
      w002467 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (w002467 c x) =
      w002467 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w002467]
    · intro v
      cases v <;> simp [w002467]
  exact RingHom.congr_fun h P

private theorem w644509 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (w002467 c x P) = WittVector.truncate n (w002467 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (w002467 c x) =
      (WittVector.truncate n).comp (w002467 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w002467]
    · intro v
      cases v <;> simp [w002467, h]
  exact RingHom.congr_fun e P

private theorem w965479 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (w223204 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, w223204]

private theorem w093886 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem w256933 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (w002467
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      w002467 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [w377777]
  simp only [w093886]

private theorem w053244 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : w678977 c x 0 a = w002467 c x
        (a.coeff 0) := by
  rw [w678977, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem w480998 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : w300491 p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : v129527 K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : v973332 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem w201548 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : w300491 p ι B) (Q : v129527 K dep) :
    ev K dep (w300491.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, w300491.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem w695311 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : w300491 p ι S) (v : v973332 dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem w323136 {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : v129527 K dep) :
    ev K dep (w317477 p dep K) Q = Q := by
  have h : (fun v : v973332 dep => (w317477 p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [w317477, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem w133835 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (w080701.w702044 p))
    {S : Type} [CommRing S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (w002467 (fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (w080701.w702044 p) (fun _ : ι => n) x : _ →+* S)
        (w002467
          (fun g => WittVector.map
            (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n)) (c g))
          (w317477 p (fun _ : ι => n) (w080701.w702044 p)) P)) := by
  rw [w256933]
  apply w644509
  intro l
  rw [w763967]
  intro j hj
  simp only [w317477, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (w695311 (K := w080701.w702044 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem w464366 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : w300491 p ι A) (Z : φ → w300491 p ζ A) (β : φ → WittVector p A) :
    w300491.map g (w916082 x Z β) =
      w916082 (w300491.map g x) (fun f => w300491.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem w900607 {γ σ ν ζ φ : Type} (ℬ : w413887 γ (σ ⊕ ν) ζ φ) (hW : ℬ.W =
    Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (w080701.w702044 p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S),
      (w002467
          (fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (w080701.w702044 p) Ω)
      (x₀ : w300491 p (σ ⊕ ν) Ω) (Z₀ : φ → w300491 p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (w080701.w702044 p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (w002467
          (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, w002467
          (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        w678977 (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, w002467 (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        w678977
            (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : v129527 (w080701.w702044 p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (w080701.w702044 p) _ (w916082 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S]
          (x : w300491 p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → w300491 p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
          (w002467 c' x ℬ.D).coeff 0 ≠ 0 → w678977 c' x Θ ℬ.W = 0 →
          (∀ f i, w002467 c' x ℬ.D * Z f i = w678977 c' x Θ (ℬ.z f i)) →
          (∀ f, w002467 c' x ℬ.D * β f = w678977 c' x Θ (ℬ.β f)) →
          ev (w080701.w702044 p) _ (w916082 x Z β) G = 0 := by
  classical
  obtain ⟨w116464, hdU⟩ : ∃ d : v129527 (w080701.w702044 p) (fun _ : σ ⊕ ν => n),
      (w002467
        (fun g => WittVector.map
          (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : σ ⊕ ν => n)) (c g))
        (w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S),
      (w002467
          (fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)) x ℬ.D).coeff 0 =
        ev (w080701.w702044 p) (fun _ : σ ⊕ ν => n) x w116464 := by
    intro S _ _ x
    rw [w763967.1 (w133835 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : w116464 = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have w462571 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away w116464) := IsLocalization.isDomain_localization w462571
  have : CharP (Localization.Away w116464) p :=
    charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) (Localization.Away w116464)).injective p
  let i₀ := IsScalarTower.toAlgHom (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : σ ⊕ ν => n)
    (Localization.Away w116464)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away w116464) w462571
  let x₀ : w300491 p (σ ⊕ ν) (Localization.Away w116464) :=
    w300491.map (i₀ : _ →+* _) (w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p))
  let c₀ := fun g => WittVector.map (algebraMap (w080701.w702044 p) (Localization.Away w116464)) (c g)
  have w385000 : (w002467 c₀ x₀ ℬ.D).coeff 0 = i₀ w116464 := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (w256933 i₀ c (w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ w116464) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w116464) w116464
  let u := WittVector.mkUnit (a := hu.unit) (A := w002467 c₀ x₀ ℬ.D)
    (by rw [w385000, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away w116464)) = w002467 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → w300491 p ζ (Localization.Away w116464) := fun f i =>
    ↑u⁻¹ * w002467 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away w116464) := fun f =>
    ↑u⁻¹ * w002467 c₀ x₀ ((ℬ.β f).coeff 0)
  have w901225 : ∀ f i, w002467 c₀ x₀ ℬ.D * Z₀ f i = w002467 c₀ x₀ ((ℬ.z f i).coeff 0) :=
      fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, w002467 c₀ x₀ ℬ.D * β₀ f = w002467 c₀ x₀ ((ℬ.β f).coeff 0) :=
      fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away w116464))
  let ι₀ : Localization.Away w116464 →+* Ω₀ := (algebraMap (FractionRing (Localization.Away w116464)) Ω₀).comp
    (algebraMap (Localization.Away w116464) (FractionRing (Localization.Away w116464)))
  have w990036 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away w116464)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away w116464) (FractionRing (Localization.Away w116464)))
  let alg : Algebra (w080701.w702044 p) Ω₀ :=
    (ι₀.comp (algebraMap (w080701.w702044 p) (Localization.Away w116464))).toAlgebra
  let j₀ : Localization.Away w116464 →ₐ[w080701.w702044 p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have w095346 : Function.Injective j₀ := w990036
  have w339904 : ∀ P, w002467 (fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω₀) (c g))
      (w300491.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (w002467 c₀ x₀ P) :=
    fun P => (w256933 j₀ c x₀ P).symm
  have w000881 : ∀ Q, ev (w080701.w702044 p) (fun _ : σ ⊕ ν => n) (w300491.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [w201548]
    change j₀ (ev _ _ (w300491.map (i₀ : _ →+* _) (w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p))) Q) = _
    rw [w201548, w323136]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, w300491.map (j₀ : _ →+* Ω₀) x₀,
    fun f => w300491.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (w095346 ((w000881 a).symm.trans (hab.trans (w000881 b))))
  · rw [w339904, WittVector.map_coeff, w385000]
    intro h
    exact hu.ne_zero (w095346 (h.trans (map_zero j₀).symm))
  · intro f i
    rw [w053244, w339904, w339904, ← w901225 f i, map_mul]
    rfl
  · intro f
    rw [w053244, w339904, w339904, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (w080701.w702044 p) _ (w916082 x₀ Z₀ β₀) G = 0 := by
    apply w095346
    rw [map_zero, ← w201548, w464366]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD w981598 w512847 hβ
  have hΘ : Θ = 0 := by rwa [hW, w678977, Polynomial.eval₂_X] at w981598
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  let w112993 := ev (w080701.w702044 p) (fun _ : σ ⊕ ν => n) x
  have hφ : w112993 w116464 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away w116464 →+* S :=
    IsLocalization.lift (M := Submonoid.powers w116464) (g := (w112993 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away w116464) a) = w112993 a := fun a =>
    IsLocalization.lift_eq _ a
  have w363611 : ∀ r, ψ (algebraMap (w080701.w702044 p) (Localization.Away w116464) r) =
      algebraMap (w080701.w702044 p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : σ ⊕ ν => n),
      hψ]
    exact w112993.commutes r
  let w663671 : Localization.Away w116464 →ₐ[w080701.w702044 p] S := { ψ with commutes' := w363611 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (w300491.map (w663671 : _ →+* S) x₀ l) := by
    intro l
    rw [w763967]
    intro j hj
    have hu : (w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [w317477, hj]
    change _ = w663671 (i₀ ((w317477 p (fun _ : σ ⊕ ν => n) (w080701.w702044 p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (w695311 (K := w080701.w702044 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have w390249 : ∀ P, w002467 (fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g))
      (w300491.map (w663671 : _ →+* S) x₀) P = WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ P) :=
    fun P => (w256933 w663671 c x₀ P).symm
  have w592256 : ∀ P, WittVector.truncate n
      (w002467 (fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ P)) := by
    intro P
    rw [← w390249]
    exact w644509 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (w663671 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ ℬ.D) *
        WittVector.map (w663671 : _ →+* S) (Z₀ f i) =
        WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, w901225 f i]
    exact w965479 n hD (w592256 ℬ.D) (w592256 _) ((w512847 f i).trans (w053244 _ _ _)) h'
  have w236181 : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (w663671 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ ℬ.D) *
        WittVector.map (w663671 : _ →+* S) (β₀ f) =
        WittVector.map (w663671 : _ →+* S) (w002467 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact w965479 n hD (w592256 ℬ.D) (w592256 _) ((hβ f).trans (w053244 _ _ _)) h'
  have e := congrArg w663671 hE
  rw [map_zero, ← w201548, w464366] at e
  rw [← e]
  refine w480998 (K := w080701.w702044 p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact w763967.1 (hx l) j hj
  · exact w763967.1 (hZS f i) j hj
  · exact w763967.1 (w236181 f) j hj

end w403962.w820376.v469580
