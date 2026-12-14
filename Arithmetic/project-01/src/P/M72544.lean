module
public import P.M00268

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

section w073423

private theorem w190403 {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (w506967 T n E) = f n ^ (E.support.sup (w986185 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (w986185 T)
  conv_rhs => rw [E.as_sum]
  simp only [w506967, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : w986185 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have w728137 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ w986185 T m := by
    simp only [Finsupp.prod, w986185, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [w728137]
  have hD : f n ^ D = f n ^ (D - w986185 T m) * f n ^ w986185 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ w986185 T m * u ^ w986185 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - w986185 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def w172160 {R : Type} [CommRing R] (f : w121505 𝒞 d₀ d' → R)
    (t : w121505 𝒞 d₀ d') : R :=
  if w761997 true t then f t * Ring.inverse (f (den true))
  else if w761997 false t then f t * Ring.inverse (f (den false))
  else if w376566 t then f t * Ring.inverse (f w197796) else f t

private theorem w213897 {R : Type} [CommRing R] (f : w121505 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f w197796))
    (E : w433030 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (w146543 E) = U * aeval (w172160 f) E := by
  classical
  unfold w146543
  rw [w190403 _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [w190403 _ _ _ (Ring.inverse (f (den false))) (by
    simpa [w761997, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [w190403 _ _ _ (Ring.inverse (f w197796)) (by
    simpa [w761997, w197796] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [w761997, den]
  have e₂ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true w197796 := by
    simp [w761997, w197796]
  have e₃ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false w197796 := by
    simp [w761997, w197796]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [w172160, w761997, w376566, den, w197796]

end w073423

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem w845457 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (w572915 c k) : w433030 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [w026991, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem w297611 {R : Type} [CommRing R] (ψ : w433030 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem w678955 {R : Type} [CommRing R] (ψ : w433030 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := w845457 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← w297611, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ w026991 c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem w883576 {R : Type} [CommRing R] (ψ : w433030 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (w678955 ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (w678955 ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem w828515 {R : Type} [CommRing R] (f : w121505 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f w197796))
    (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (w480907 : Ideal.span (w083519 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (w215657 (d₀ := d₀) (d' := d') w083519 g e a a' i) = 0 := by
  have hz : ∀ E : w433030 𝒞 d₀ d',
      aeval f (w146543 E) = 0 ↔ (aeval (w172160 f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := w213897 f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.w526785 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.w526785, ∀ k, aeval f (w146543
        (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ w083519, ∀ k, aeval f (w146543
        (w208096 c (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact w883576 _ c _ _ (hrel.trans w480907.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem w432439 (ζ : w121505 𝒞 d₀ d' → ℤ) (E : w433030 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem w517460 : w922907 := by
  intro 𝒞 d₀ d' g e a a' a₀ α w083519 w480907
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : w433030 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [w432439, Int.cast_eq_zero]
    simp only [hcast]
    exact w828515 _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      w083519 w480907 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [w641284, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact w828515 x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      w083519 w480907 g e a a'

end w439130.w611278
