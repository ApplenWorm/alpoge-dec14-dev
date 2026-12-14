import P.M94713
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311.v191352

variable {N : ℕ}

theorem w143180 {A : Type} [CommRing A] {I : Ideal (v288669 N A)} {f : v288669 N A} : f ∈ v609327 I ↔ v795985 I f := Iff.rfl

theorem w654590 {A : Type} [CommRing A] (I : Ideal (v288669 N A)) : I ≤ v609327 I :=
  fun f hf => w143180.2 fun _ => ⟨0, by simpa using hf⟩

theorem w182079 {A : Type} [CommRing A] (I : Ideal (v288669 N A)) : v609327 (v609327 I) = v609327 I := by
  refine le_antisymm (fun f hf => w143180.2 fun l => ?_) (w654590 _)
  obtain ⟨u, hu⟩ := w143180.1 hf l
  obtain ⟨v, w573381⟩ := w143180.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact w573381⟩

theorem w081381 {A : Type} [CommRing A] {I I' : Ideal (v288669 N A)} (h : I ≤ I') : v609327 I ≤ v609327 I' :=
  fun _ hf => w143180.2 fun l => (w143180.1 hf l).imp fun _ hu => h hu

theorem w630237 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (v288669 N A)) :
    (v609327 I).map (map ψ) ≤ v609327 (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (w143180.2 fun l =>
    (w143180.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem w226692 {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (v288669 N B)) :
    v609327 ((v609327 M).map (map φ)) = v609327 (M.map (map φ)) :=
  le_antisymm ((w081381 (w630237 φ M)).trans (w182079 _).le) (w081381 (Ideal.map_mono (w654590 M)))

def w396367 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : v288669 N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem w788577 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : v288669 N R) :
    w396367 φ x w (g * f) = eval₂ φ x g * w396367 φ x w f + eval₂ φ x f * w396367 φ x w g := by
  unfold w396367
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem w796016 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : v288669 N R) :
    w396367 φ x w (g + f) = w396367 φ x w g + w396367 φ x w f := by
  unfold w396367
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem w675857 {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : v288669 N R) : w396367 φ x w (map ψ f) = w396367 (φ.comp ψ) x w f := by
  simp only [w396367, pderiv_map, eval₂_map]

def w420966 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (v288669 N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ w396367 φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [w796016, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [w396367]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, w788577, hf.1, hf.2]; simp⟩

theorem w191185 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : v288669 N R) :
    f ∈ w420966 φ x w ↔ eval₂ φ x f = 0 ∧ w396367 φ x w f = 0 := Iff.rfl

theorem w394622 {R k : Type} [CommRing R] [Field k] (I : Ideal (v288669 N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ v466447 I φ x ↔ ∀ f ∈ I, w396367 φ x w f = 0 := Iff.rfl

theorem w892805 {A : Type} [CommRing A] (I : Ideal (v288669 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    w662836 (v609327 I) φ x ↔ w662836 I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (w654590 I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := w143180.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem w893019 {A : Type} [CommRing A] (I : Ideal (v288669 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : w662836 I φ x) : v466447 (v609327 I) φ x = v466447 I φ x := by
  have hs := (w892805 I φ x).2 h
  ext w
  rw [w394622, w394622]
  refine ⟨fun hw f hf => hw f (w654590 I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := w143180.1 hf l
  have := hw _ hu
  rw [w788577, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem w164572 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (v288669 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : w662836 (I.map (map ψ)) φ x ↔ w662836 I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem w635409 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (v288669 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : w662836 I (φ.comp ψ) x) :
    v466447 (I.map (map ψ)) φ x = v466447 I (φ.comp ψ) x := by
  ext w
  rw [w394622, w394622]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← w675857]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ w420966 φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, w191185, eval₂_map, w675857]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((w191185 φ x w g).1 (this hg)).2

theorem w327051 {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (v288669 N A)} (γ : w915440 N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), w662836 I φ x ↔ w662836 I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), w662836 I' φ x → v466447 I φ x = v466447 I' φ x) :
    w487496 n a b e I γ → w487496 n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have w434639 : w662836 I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, w477261, hc, w107972⟩ := h2 k φ x hx ((hon k φ x).2 w434639).2
  exact ⟨w, c, hw, w477261.trans (htan k φ x w434639), hc, w107972⟩

theorem w025293 {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (v288669 N A)) (γ : w915440 N n a A) :
    w487496 n a b e (v609327 I) γ ↔ w487496 n a b e I γ :=
  ⟨w327051 γ (fun _ _ φ x => w892805 I φ x) (fun _ _ φ x h => w893019 I φ x h),
    w327051 γ (fun _ _ φ x => (w892805 I φ x).symm) (fun _ _ φ x h => (w893019 I φ x ((w892805 I φ x).1 h)).symm)⟩

theorem w761668 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (v288669 N A))
    (γ : w915440 N n a A) (h : w487496 n a b e I γ) :
    w487496 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : w662836 I (φ.comp ψ) x := (w164572 ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, w477261, hc, w107972⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, w477261.trans (w635409 ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact w107972 l S

theorem w025589 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (v288669 N A)) (h : w678714 I) :
    w678714 (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((w164572 ψ I φ x).2 hx)

theorem w562717 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (v288669 N A)) {n d a b : ℕ}
    (h : w887255 n d a b I) : w887255 n d a b (v609327 (I.map (map ψ))) := by
  obtain ⟨w469651, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (w025293 (I.map (map ψ)) _).2 (w761668 ψ I γ hcan)⟩⟩
  · have h1 : v609327 (Ideal.span {g | g ∈ v609327 (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ v609327 (I.map (map ψ)) :=
      (w081381 (Ideal.span_le.2 fun g hg => hg.1)).trans (w182079 _).le
    have h0 : I ≤ v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => w143180.2 ((w469651 f).1 hf)
    have h2 : I.map (map ψ) ≤ v609327 (Ideal.span {g | g ∈ v609327 (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((w630237 ψ _).trans (w081381 ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨w654590 _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (w081381 h2).trans (w182079 _).le
    exact ⟨fun hf => w143180.1 (h3 hf), fun hf => h1 (w143180.2 hf)⟩
  · obtain ⟨P, hP, hiff, w745081⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, w745081⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : v288669 N A →+* v288669 N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← w143180, ← w143180, w226692, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (v288669 N A)) (f : v288669 N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), w662836 I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (v288669 N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : v288669 N A →+* FractionRing (v288669 N A ⧸ P) :=
      (algebraMap (v288669 N A ⧸ P) (FractionRing (v288669 N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (v288669 N A ⧸ P) (FractionRing (v288669 N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have w000881 : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (v288669 N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : w662836 I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [w000881]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [w000881] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end w675311.v191352

theorem w675311.w854221 : w675311.w519771 := by
  intro N A _ I
  exact ⟨w675311.v191352.w654590 I, w675311.v191352.w182079 I, fun _ h => w675311.v191352.w081381 h,
    fun _ _ φ x => ⟨w675311.v191352.w892805 I φ x, w675311.v191352.w893019 I φ x⟩, fun f hf l => w675311.v191352.null I f hf l,
    fun _ _ _ _ γ => w675311.v191352.w025293 I γ,
    fun _ _ ψ => ⟨w675311.v191352.w630237 ψ I, fun _ _ φ x => ⟨w675311.v191352.w164572 ψ I φ x, w675311.v191352.w635409 ψ I φ x⟩,
      fun _ _ _ _ γ h => w675311.v191352.w761668 ψ I γ h, w675311.v191352.w025589 ψ I, fun _ _ _ _ h => w675311.v191352.w562717 ψ I h⟩⟩
