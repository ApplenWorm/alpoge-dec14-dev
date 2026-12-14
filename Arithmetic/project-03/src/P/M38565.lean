module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

section w073423

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem w913675 (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : w506967 T n E = E := by
  have h0 : ∀ m ∈ E.support, w986185 T m = 0 := by
    intro m hm
    simp only [w986185, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (w986185 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold w506967
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem w239867 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (w506967 T n E) = (u : R) ^ (E.support.sup (w986185 T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold w506967
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : w986185 T m ≤ E.support.sup (w986185 T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have w728137 : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ w986185 T m := by
    simp only [w986185, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [w728137]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ w986185 T m * (↑u⁻¹ : R) ^ w986185 T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end w073423

section w410055

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem w569246 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : w167703 (c.map f) d (h.map f) i = f (w167703 c d h i) := by
  simp [w167703, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem w917248 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    w880696 (c.map f) d (h.map f) = f (w880696 c d h) := by
  rw [w880696, w880696, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [w410636, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, w569246 f hc]

private theorem w385689 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem w793413 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, w167703 c d h i * r ^ (i : ℕ) := by
  have w579870 := w385689 hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have w795580 : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' w795580, Finset.sum_range]
  rfl

private theorem w232985 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (w880696 c d h)) : IsUnit (h.eval r) := by
  have w579870 := w385689 hc hd hr
  let M := w410636 c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have w573381 : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => w793413 hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [w573381, Finset.sum_eq_single ⟨0, w579870⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem w530680 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, w167703 c d h i = 0) : h.eval r = 0 := by
  rw [w793413 hc hd hr]
  simp [h0]

end w410055

section w988133

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def w785249 : w433030 𝒞 d₀ d' →+* w433030 𝒞 d₀ d' :=
  (aeval fun t : w121505 𝒞 d₀ d' =>
    if w761997 true t then (X t : w433030 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem w484074 (t : w121505 𝒞 d₀ d') :
    w785249 (X t) = if w761997 true t then (X t : w433030 𝒞 d₀ d') else 0 := by
  simp [w785249]

private theorem w375306 {E : w433030 𝒞 d₀ d'} (hE : w785249 E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, w761997 true i := by
  have hmem : E ∈ supported ℤ {t : w121505 𝒞 d₀ d' | w761997 true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : w785249 E ∈ (aeval fun t : w121505 𝒞 d₀ d' =>
        if w761997 true t then (X t : w433030 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem w595219 {t : w121505 𝒞 d₀ d'} (ht : w761997 true t) :
    ¬ w376566 t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [w761997, w376566]

private theorem w813346 {t : w121505 𝒞 d₀ d'} (ht : w761997 true t) :
    ¬ w761997 false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [w761997]

private theorem w845457 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (w572915 c k) : w433030 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [w026991, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem w225616 :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map w785249 = w026991 true := by
  simp [w026991, Polynomial.map_sum, w761997, w572915]

private theorem w480678 :
    (w114471 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map w785249 = w114471 true := by
  simp [w114471, w591450, Polynomial.map_sum, w761997, w155841]

private theorem w647154 (v : 𝒞.θ ⊕ 𝒞.η) :
    (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map w785249 = w650741 true v := by
  rcases v with a | j
  · simp [w650741, w130527, Polynomial.map_sum, w480678, w761997, w581720]
  · simp [w650741, w591450, Polynomial.map_sum, w761997, w744859]

private theorem w297611 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map w785249 =
      aeval (w650741 true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, w647154]

private theorem w993232 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    w785249 (w167703 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (w650741 true) G) k) =
      w167703 (w026991 true) d' (aeval (w650741 true) G) k := by
  rw [← w569246 _ (w845457 true).1, w225616, w297611]

private theorem w352941 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w785249 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (w650741 true) G)) = w880696 (w026991 true) d' (aeval (w650741 true) G) := by
  rw [← w917248 _ (w845457 true).1, w225616, w297611]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w026730 (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (w322904 true x ρ) G = ((aeval (w650741 true) G).map (w335304 x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, w322904]

private theorem w282911 (x : w300491 p (w121505 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : w433030 𝒞 d₀ d') (hE : w785249 E = E) :
    aeval x (w146543 E) =
      (u : WittVector p S) ^ (E.support.sup (w986185 (w761997 true))) *
        w335304 x E := by
  have w573381 := w375306 hE
  unfold w146543
  rw [w913675 w376566 w197796 E fun m hm i hi => w595219 (w573381 m hm i hi),
    w913675 (w761997 false) (den false) E
      fun m hm i hi => w813346 (w573381 m hm i hi),
    w239867 (w761997 true) (den true) E x (w923613 x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := w573381 m hm i hi
    simp [w923613, hi', hu]

end w988133

private theorem w958362 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem w349306 (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.w526785, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have w477261 : Submodule.span _ (𝒞.w526785 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← w477261] at hG
  have hle : Ideal.span (𝒞.w526785 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem w963496 : w904445 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ w214820 hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := w958362 _ hden
  have hc := w845457 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have w388551 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).Monic :=
    hc.1.map _
  have w759043 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨w349306 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', w167703 ((w026991 true).map (w335304 x)) d'
        ((aeval (w650741 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (w335304 x)) k = 0 := by
      intro k
      have h1 := w214820 (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          w167703 (w026991 true) d' (aeval (w650741 true) G) k := rfl
      rw [h2, w282911 x u hu.symm _ (w993232 G k)] at h1
      rw [w569246 _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [w026730]
    exact w530680 w388551 w759043 hρ _ h0
  · have hW := w958362 _ hΔ
    rw [w282911 x u hu.symm _ (w352941 _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← w917248 _ hc.1] at hN
    have h4 := w232985 w388551 w759043 hρ _ hN
    rw [w026730]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end w439130.w611278
