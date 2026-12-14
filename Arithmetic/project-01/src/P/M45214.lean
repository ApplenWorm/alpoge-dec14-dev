module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial w357961 w357961.w560388.w846893 w121505

section w073423

variable {ι A : Type} [CommRing A]

private lemma w666306 (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ w986185 T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, w986185, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma w846227 (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (w506967 T n E) =
      f n ^ E.support.sup (w986185 T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [w506967, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), w666306 T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := w986185 T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end w073423

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma w395114 {c : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) : ¬ w376566 t := by
  rcases t with ⟨c', v⟩ | t
  · simp [w376566]
  · simp [w761997] at h

private lemma w813346 {t : w121505 𝒞 d₀ d'} (h : w761997 true t) :
    ¬ w761997 false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [w761997] at h
  · simp only [w761997] at h ⊢
    simp [h]
  · simp [w761997] at h

private lemma w270970 (c c' : Bool) :
    ¬ w761997 c (den c' : w121505 𝒞 d₀ d') := by
  simp [w761997, den]

private lemma w675772 (c : Bool) :
    ¬ w761997 c (w197796 : w121505 𝒞 d₀ d') := by
  simp [w761997, w197796]

private lemma w247833 : ¬ w376566 (w197796 : w121505 𝒞 d₀ d') := by
  simp [w376566, w197796]

private lemma w282911 (x : w300491 p (w121505 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x w197796)) (E : w433030 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (w146543 E) = k * w335304 x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : w121505 𝒞 d₀ d' → WittVector p S,
      g = fun t => if w761997 true t then w923613 x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : w121505 𝒞 d₀ d' → WittVector p S,
      g = fun t => if w376566 t then x t else w923613 x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [w270970, ↓reduceIte]
  have v₂ : g₂ w197796 = x w197796 := by
    rw [hg₂]
    simp only [w247833, w923613, w675772, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if w761997 true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : w761997 true t
    · simp only [h, w923613, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if w761997 false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : w761997 false t
    · have h₁ := w395114 h
      have h₂ : ¬ w761997 true t := fun h' => w813346 h' h
      simp only [h, h₁, h₂, w923613, ↓reduceIte]
    · by_cases h' : w376566 t
      · have h₂ : ¬ w761997 true t := fun h'' => w395114 h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : w761997 true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, w923613, ↓reduceIte]
  have e₃ : ∀ t, w923613 x t =
      if w376566 t then g₂ t * Ring.inverse (g₂ w197796) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : w376566 t
    · have h₁ : ¬ w761997 true t := fun h' => w395114 h' h
      have h₂ : ¬ w761997 false t := fun h' => w395114 h' h
      simp only [h, h₁, h₂, w923613, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have w188269 : IsUnit (g₂ w197796) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, w146543, w846227 _ _ _ x g₁ ht e₁,
    w846227 _ _ _ g₁ g₂ u₁ e₂, w846227 _ _ _ g₂ (w923613 x) w188269 e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma w652642 {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma w655537 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (w880696 c d h) = w880696 (c.map f) d (h.map f) := by
  unfold w880696
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w410636, w167703,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma w337145 {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (w146431 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    w880696 c c.natDegree h = 0 := by
  unfold w880696
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, w146431⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree w146431]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, w410636, w167703, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma w625758 {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : w880696 c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have w173639 : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w173639
    exact hc.ne_zero w173639.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (w337145 hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← w173639]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← w173639]
    rw [hs]
    ring

private lemma w983324 {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (w432456 : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (w432456 σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have w728137 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at w728137
  rw [← w728137]
  rfl

private lemma w517687 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma w956783 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold w026991
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem w797455 : w062739 := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  simp only [w641284, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := w652642 hunit
  obtain ⟨hunit, -⟩ := w652642 hunit
  obtain ⟨hunit, -⟩ := w652642 hunit
  obtain ⟨hden, hnorm⟩ := w652642 hunit
  obtain ⟨hden, w168253⟩ := w652642 hden
  obtain ⟨w296073, hfalse⟩ := w652642 hden
  obtain ⟨hnt, w581550⟩ := w652642 hnorm
  obtain ⟨hnt, -⟩ := w652642 hnt
  obtain ⟨hnt, -⟩ := w652642 hnt
  obtain ⟨w581550, -⟩ := w652642 w581550
  obtain ⟨w581550, -⟩ := w652642 w581550
  have hdisc : IsUnit ((MvPolynomial.aeval x (w146543 (w880696 (w026991 c) d'
      (derivative (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [w581550, hnt]
  obtain ⟨k, hk⟩ := w282911 x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ w296073.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ w168253.ne_zero)
    (w880696 (w026991 c) d' (derivative (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have w107972 := (w652642 hdisc).2
  have w295639 := (w517687 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)
  have w795580 :
      ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).natDegree = d' := by
    rw [(w517687 c).natDegree_map, w956783]
  rw [w655537 _ (w517687 c), ← derivative_map] at w107972
  change IsUnit (WittVector.constantCoeff _) at w107972
  rw [w655537 _ w295639, ← derivative_map] at w107972
  have hsep := w625758 (w295639.map _)
    (by rw [w295639.natDegree_map WittVector.constantCoeff, w795580]; exact w107972.ne_zero)
  obtain ⟨ρ, w432456, hinj, w683728⟩ := hroots p S d' _ w295639 w795580 hsep
  refine ⟨ρ, w983324 w295639 w795580 ρ ?_ w432456, hinj, w683728⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end w439130.w611278
