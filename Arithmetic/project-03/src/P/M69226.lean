module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

section w247492

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem w088059 (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    w986185 T m = 0 := by
  unfold w986185
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem w913675 (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    w506967 T n E = E := by
  have hz : ∀ m ∈ E.support, w986185 T m = 0 := fun m hm =>
    w088059 T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (w986185 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold w506967
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem w120022 (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (w506967 T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold w506967 at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem w239867 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (w506967 T n E) =
      x n ^ (E.support.sup (w986185 T)) * eval₂ (Int.castRingHom R) y E := by
  unfold w506967
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : w986185 T m ≤ E.support.sup (w986185 T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have w728137 : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ w986185 T m := by
    rw [Finsupp.prod, w986185, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), w728137]
  have w462571 : x n ^ (E.support.sup (w986185 T)) = x n ^ w986185 T m *
      x n ^ (E.support.sup (w986185 T) - w986185 T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [w462571]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end w247492

section w550507

open Polynomial in
private def w856024 (c : Bool) :
    MvPolynomial.supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t} →+* w433030 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t}).val.toRingHom

private def w987052 (c : Bool) : Subring (Polynomial (w433030 𝒞 d₀ d')) :=
  Polynomial.liftsRing (w856024 c)

private theorem w929585 {c : Bool} {t : w121505 𝒞 d₀ d'} (h : w761997 c t) :
    Polynomial.C (X t) ∈ w987052 c := by
  rw [w987052, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (w856024 c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem w411845 (c : Bool) :
    (Polynomial.X : Polynomial (w433030 𝒞 d₀ d')) ∈ w987052 c := by
  rw [w987052, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem w280267 {c : Bool} {t : Fin d' → w121505 𝒞 d₀ d'}
    (h : ∀ k, w761997 c (t k)) : w591450 (fun k => X (t k)) ∈ w987052 c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (w929585 (h k)) (Subring.pow_mem _ (w411845 c) _)

private theorem w108289 (c : Bool) :
    w114471 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ w987052 c :=
  w280267 fun _ => rfl

private theorem w708728 {c : Bool} {t : Fin d₀ → w121505 𝒞 d₀ d'}
    (h : ∀ k, w761997 c (t k)) : w130527 c (fun k => X (t k)) ∈ w987052 c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (w929585 (h k))
    (Subring.pow_mem _ (w108289 c) _)

private theorem w615843 (c : Bool) :
    w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ w987052 c :=
  Subring.add_mem _ (Subring.pow_mem _ (w411845 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (w929585 rfl) (Subring.pow_mem _ (w411845 c) _))

private theorem w128333 (c : Bool) :
    w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ w987052 c :=
  Subring.add_mem _ (Subring.pow_mem _ (w411845 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (w929585 rfl) (Subring.pow_mem _ (w411845 c) _))

private theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w980103 (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    w650741 (d₀ := d₀) (d' := d') c v ∈ w987052 c := by
  rcases v with a | j
  · exact w708728 fun _ => rfl
  · exact w280267 fun _ => rfl

private theorem w151176 (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (w650741 (d₀ := d₀) (d' := d') c) G ∈ w987052 c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (w980103 c)

private theorem w041332 {c : Bool} {q r : Polynomial (w433030 𝒞 d₀ d')}
    (hq : q ∈ w987052 c) (hr : r ∈ w987052 c) : q.comp r ∈ w987052 c := by
  rw [w987052, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem w661657 {c : Bool} {h : Polynomial (w433030 𝒞 d₀ d')}
    (hh : h ∈ w987052 c) (k : Fin d') :
    w208096 c h k ∈ MvPolynomial.supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t} := by
  have hm := w128333 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [w987052, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, w295639⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (w517687 c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold w208096 w167703
  rw [← hq', ← Polynomial.map_modByMonic _ w295639, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem w297532 (g : ℕ) (c : Bool) (i : v102691 𝒞 d') :
    ∀ t ∈ (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, w761997 c t := by
  have key : w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact w661657 (w041332 (w615843 c)
        (w108289 c)) k
    · exact w661657 (w151176 c _) k
    · refine w661657 (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (w280267 (t := fun k => w723223 c f k) fun _ => rfl)
          (Subring.pow_mem _ (w151176 c _) _))
        (Subring.pow_mem _
          (w280267 (t := fun k => w727109 c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem w395114 {c : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) : ¬ w376566 t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [w761997, w376566]

private theorem w047440 {c c' : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) (hc : c' ≠ c) : ¬ w761997 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [w761997]; try exact fun h' => hc h'.symm)

private theorem w270970 (c c' : Bool) :
    ¬ w761997 c' (den c : w121505 𝒞 d₀ d') := by
  simp [w761997, den]

private theorem w780566 {c : Bool} (E : w433030 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, w761997 c t) :
    w146543 E = w506967 (w761997 c) (den c) E := by
  unfold w146543
  rw [w913675 _ _ E fun t ht => w395114 (hE t ht)]
  cases c
  · refine w913675 _ _ _ fun t ht => ?_
    rcases w120022 _ _ E t ht with h | rfl
    · exact w047440 (hE t h) (by decide)
    · exact w270970 _ _
  · rw [w913675 (w761997 false) _ E fun t ht =>
      w047440 (hE t ht) (by decide)]

end w550507

def w647004 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) (R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (w026991 c).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (w080701.w702044 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, w521261 g a b a₀ c P x (ρ σ)

section Shape

variable {p : ℕ} [hp : Fact p.Prime]

private theorem w610471 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem w051029 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem v560718 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (w610471 _) w051029
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def w631721 {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : w300491 p (w121505 𝒞 d₀ d') S) :
    w300491 p (w121505 𝒞 d₀ d') S :=
  fun t => if v232321 c t then WittVector.teichmuller p l * x t else x t

private theorem w103683 {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem w403548 {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (t : w121505 𝒞 d₀ d') (ht : t ≠ den c) :
    w923613 (w631721 c l x) t = w923613 x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [w923613, w631721, w761997, v232321, w376566]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [w923613, w631721, w761997, v232321, den,
        w103683 hT]
    · cases c <;> cases c' <;> simp_all [w923613, w631721, w761997, v232321, den]
  · cases c <;> simp [w923613, w631721, w761997, v232321, w376566, w197796]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : w433030 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem w094714 {v : Fin d' → w121505 𝒞 d₀ d'} (w573381 : ∀ k, v k ≠ den c) :
    (w591450 fun k => X (v k)).map f₁ = (w591450 fun k => X (v k)).map f₂ := by
  simp only [w591450, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (w573381 _)]

private theorem w145772 : (w114471 c).map f₁ = (w114471 c).map f₂ :=
  w094714 f₁ f₂ c hX fun k => by simp [w155841, den]

private theorem w045305 {v : Fin d₀ → w121505 𝒞 d₀ d'} (w573381 : ∀ k, v k ≠ den c) :
    (w130527 c fun k => X (v k)).map f₁ = (w130527 c fun k => X (v k)).map f₂ := by
  simp only [w130527, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, w145772 f₁ f₂ c hX, hX _ (w573381 _)]

private theorem w169737 : (w335294 c).map f₁ = (w335294 c).map f₂ := by
  simp only [w335294, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (w754674 c k) (by simp [w754674, den])]

private theorem w892172 : (w026991 c).map f₁ = (w026991 c).map f₂ := by
  simp only [w026991, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (w572915 c k) (by simp [w572915, den])]

private theorem w472876 :
    (Polynomial.derivative (w335294 c)).map f₁ = (Polynomial.derivative (w335294 c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, w169737 f₁ f₂ c hX]

private theorem w615173 (f : 𝒞.Φ) :
    (w252135 c f).map f₁ = (w252135 c f).map f₂ :=
  w094714 f₁ f₂ c hX fun k => by simp [w723223, den]

private theorem w590375 (v : 𝒞.θ ⊕ 𝒞.η) :
    (w650741 c v).map f₁ = (w650741 c v).map f₂ := by
  rcases v with a | j
  · exact w045305 f₁ f₂ c hX fun k => by simp [w581720, den]
  · exact w094714 f₁ f₂ c hX fun k => by simp [w744859, den]

end Blocks

section w016305

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w178614 (c : Bool) {l : S} (hl : IsUnit l)
    (x : w300491 p (w121505 𝒞 d₀ d') S)
    (t : w121505 𝒞 d₀ d') (ht : t ≠ den c) :
    w335304 (w631721 c l x) (X t) = w335304 x (X t) := by
  simp only [w335304, eval₂Hom_X']
  exact w403548 c hl x t ht

private theorem w299941 (c : Bool) {l : S} (hl : IsUnit l)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) :
    w322904 c (w631721 c l x) ρ = w322904 c x ρ := by
  funext v
  simp only [w322904]
  rw [w590375 _ _ c (w178614 c hl x)]

private theorem w942332 [Algebra (w080701.w702044 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) :
    w521261 g a b a₀ c P (w631721 c l x) ρ = w521261 g a b a₀ c P x ρ := by
  have hX := w178614 c hl x
  simp only [w521261, w299941 c hl x ρ, w472876 _ _ c hX,
    w145772 _ _ c hX, w615173 _ _ c hX]

end w016305

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def w087422 (𝒞 : Cone) (d₀ d' p : ℕ) : v973332 (w651953 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem w187139 {c : Bool} {t : w121505 𝒞 d₀ d'} (ht : w761997 c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [w761997, den] at ht

private theorem w058191 {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (v : v973332 (w651953 𝒞 d₀ d')) (w573381 : v232321 c v.1.1) :
    (w631721 c l x v.1.1).coeff v.1.2 = l ^ w087422 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [w651953] at hj; omega
  simp only [w631721, w573381, ↓reduceIte, w087422]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [v560718, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def w577890 {S : Type} [CommRing S] [Algebra (w080701.w702044 p) S]
    (x : w300491 p (w121505 𝒞 d₀ d') S)
    (R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (w080701.w702044 p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (w087422 𝒞 d₀ d' p) m

private theorem w466353 {S : Type} [CommRing S] [CharP S p]
    [Algebra (w080701.w702044 p) S]
    (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S) (R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'))
    (w573381 : ∀ v ∈ R.vars, v232321 c v.1.1) (l : S) :
    ev (w080701.w702044 p) _ (w631721 c l x) R = (w577890 x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [w577890, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, v232321 c v.1.1 := fun v hvm =>
    w573381 v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ w087422 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [w058191 c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ w087422 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (w087422 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem w826569 {S : Type} [CommRing S] [Algebra (w080701.w702044 p) S]
    (x : w300491 p (w121505 𝒞 d₀ d') S) (R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')) (n : ℕ) :
    (w577890 x R).coeff n =
      ev (w080701.w702044 p) _ x (weightedHomogeneousComponent (w087422 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, w577890, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (w087422 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem w351664 (m : v174850 (w651953 𝒞 d₀ d')) :
    v957260 p (1 : w121505 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (w087422 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, w269440, w087422, w651953, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem w507861 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (w080701.w702044 p) S] (g : ℕ) (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have w573381 := w297532 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, w761997 c t → x t = w923613 x t * x (den c) := by
    intro t ht
    have w107972 : w923613 x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ w761997 true t := w047440 ht (by decide)
        simp [w923613, h1, ht]
      · simp [w923613, ht]
    rw [w107972, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [w780566 _ w573381, w239867 _ _ _ x (w923613 x) w573381 hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem w830617 {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth} {R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')}
    (hR : w647004 p g a b a' a₀ c P R) (w573381 : ∀ v ∈ R.vars, v232321 c v.1.1) :
    ∃ R', w972122 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (w087422 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [w271546, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (w087422 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, w351664, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply w573381
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ w005232 hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (w080701.w702044 p) S).injective
    have w775088 := w507861 g c x w005232 hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, w521261 g a b a₀ c P x (ρ σ) with hT
    have w107972 : ∀ l : S, l ≠ 0 → (w577890 x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := w178614 c hlu x
      have hden : (w631721 c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : v232321 c (den c : w121505 𝒞 d₀ d') := by cases c <;> simp [v232321, den]
        simp [w631721, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← w466353 c x R w573381 l, hR S (w631721 c l x) ρ ?_ ?_ ?_]
      · simp only [w942332 g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← w775088 i]
        simp only [w335304]
        exact eval₂Hom_congr' rfl (fun t ht _ => w403548 c hlu x t
          (w187139 (w297532 g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [w892172 _ _ c hX, hsplit]
    have hQ : w577890 x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, w107972 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← w826569, hc]
    simp

end w439130.w611278
