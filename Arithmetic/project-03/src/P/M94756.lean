module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893

section w728993

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w940757 (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem w892478 (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [w940757 t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem w778340 (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem w814017 (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [w778340, w778340, ht]

private theorem w439126 [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := w940757 t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have w745081 : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, w745081, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := w814017 _ hu0
  rw [hsum, w892478, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end w728993

section w981617

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem w913675 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : w506967 T n E = E := by
  have w211270 : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, w986185 T m = 0 := by
    intro m hm
    unfold w986185 Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (w211270 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (w986185 T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold w506967
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem w978825 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : w506967 T n E ∈ supported ℤ (insert n s) := by
  have w211270 : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold w506967
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact w211270 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem w313256 {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ w986185 T m := by
  unfold w986185 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem w239867 {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (w506967 T n E) = x n ^ (E.support.sup (w986185 T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold w506967
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : w986185 T m ≤ E.support.sup (w986185 T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    w313256 T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end w981617

section w007911

variable {𝒞 : Cone} {d₀ d' : ℕ}

open w121505

private theorem w652869 {c c' : Bool} {t : w121505 𝒞 d₀ d'} (h : w761997 c t)
    (h' : w761997 c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [w761997]

private theorem w595219 {c : Bool} {t : w121505 𝒞 d₀ d'} (h : w761997 c t) :
    ¬ w376566 t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [w761997, w376566]

private theorem w270970 (c c' : Bool) :
    ¬ w761997 c (den c' : w121505 𝒞 d₀ d') := by
  simp [w761997, den]

private theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w788125 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w001704 (c : Bool) {E : w433030 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | w761997 c t}) (x : w300491 p (w121505 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (w146543 E) = x (den c) ^ N * w335304 x E := by
  have w211270 : (E.vars : Set (w121505 𝒞 d₀ d')) ⊆ {t | w761997 c t} :=
    mem_supported.mp hE
  have w168253 : w506967 w376566 w197796 E = E :=
    w913675 _ hE fun i hi => w595219 hi
  have w107972 : aeval (fun i => if w761997 c i then x i * Ring.inverse (x (den c)) else x i) E =
      w335304 x E := by
    rw [w335304, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : w761997 c i :=
      w211270 ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ w761997 true i := fun h => absurd (w652869 hci h) (by decide)
      simp [w923613, hci, hnt]
    · simp [w923613, hci]
  unfold w146543
  rw [w168253]
  cases c
  · have hmem := w978825 (w761997 false) (n := den false) hE
    rw [w913675 (w761997 true) hmem, w239867 _ x hu]
    · exact ⟨_, by rw [w107972]⟩
    · rintro i (rfl | hi)
      · exact w270970 _ _
      · exact fun h => absurd (w652869 hi h) (by decide)
  · rw [w913675 (w761997 false) hE, w239867 _ x hu]
    · exact ⟨_, by rw [w107972]⟩
    · exact fun i hi h => absurd (w652869 hi h) (by decide)

private theorem w725367 (g : ℕ) (c : Bool) (k : Fin d') :
    w026056 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t} := by
  set B := supported ℤ {t : w121505 𝒞 d₀ d' | w761997 c t}
  have hX : ∀ t : w121505 𝒞 d₀ d', w761997 c t → (X t : w433030 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let w871141 : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (w754674 c k), hX _ (by simp [w761997, w754674])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (w572915 c k), hX _ (by simp [w761997, w572915])⟩ *
      Polynomial.X ^ (k : ℕ)
  let w855738 : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (w155841 c k), hX _ (by simp [w761997, w155841])⟩ *
      Polynomial.X ^ (k : ℕ)
  have w171211 : w871141.map (algebraMap B (w433030 𝒞 d₀ d')) = w335294 c := by
    simp [w871141, w335294, Polynomial.map_sum]
  have w762171 : mc'.map (algebraMap B (w433030 𝒞 d₀ d')) = w026991 c := by
    simp [mc', w026991, Polynomial.map_sum]
  have hpe : w855738.map (algebraMap B (w433030 𝒞 d₀ d')) = w114471 c := by
    simp [w855738, w114471, w591450, Polynomial.map_sum]
  have w295639 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : w026056 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((w871141.comp w855738) %ₘ mc').map (algebraMap B (w433030 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ w295639, Polynomial.map_comp, w171211, w762171, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end w007911

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open w121505 Polynomial

private theorem w459661 {g : ℕ} {c : Bool}
    {x : w300491 p (w121505 𝒞 d₀ d') S}
    (w394419 : ∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ = 0) :
    ((w335294 c).map (w335304 x)).eval (((w114471 c).map (w335304 x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := w001704 c (w725367 g c k) x hu
    have h := w394419 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have w295639 := w517687 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((w335294 c).comp (w114471 c) %ₘ w026991 c).map (w335304 x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ w295639)
        ((w788125 c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ w295639, modByMonic_eq_zero_iff_dvd (w295639.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem w480998 (y y' : w300491 p ι S) (F : v129527 K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open w121505 in
public theorem w321675 : w901655 := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' w394419 hu hρ w694965 h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have w690632 : (((w114471 c).map (w335304 x)).eval ρ).coeff 0 =
      (((w114471 c).map (w335304 x)).eval ρ').coeff 0 := w814017 _ h0
  have hD : (((Polynomial.derivative (w335294 c)).map (w335304 x)).eval
      (((w114471 c).map (w335304 x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (w335294 c)).map (w335304 x)).eval
        (((w114471 c).map (w335304 x)).eval ρ')).coeff 0 := w814017 _ w690632
  have hy0 : ∀ v, (w322904 c x ρ v).coeff 0 = (w322904 c x ρ' v).coeff 0 :=
    fun v => w814017 _ h0
  have hB0 : ∀ f, (((w252135 c f).map (w335304 x)).eval ρ).coeff 0 =
      (((w252135 c f).map (w335304 x)).eval ρ').coeff 0 := fun f => w814017 _ h0
  have w313138 : (∀ f, ev (w080701.w702044 p) 𝒞.depth (w322904 c x ρ) (P f) =
      ev (w080701.w702044 p) 𝒞.depth (w322904 c x ρ') (P f)) →
      w521261 g a b a₀ c P x ρ = w521261 g a b a₀ c P x ρ' := by
    intro w000881
    simp only [w521261, hD, hB0, w000881, hy0]
  by_cases hD0 : (((Polynomial.derivative (w335294 c)).map (w335304 x)).eval
      (((w114471 c).map (w335304 x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine w313138 fun f => w480998 _ _ _ fun m hm v w573381 => ?_
      have hw : Finsupp.weight (fun v : w560388.w846893.v973332 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have w495259 : m v ≠ 0 := Finsupp.mem_support_iff.mp w573381
      have w523915 : v.1.2 = 0 := by
        have := hw v w573381
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left w495259
      rw [w523915]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [w521261, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have w460286 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [w521261, ← hD, hD0, zero_pow w460286, zero_mul]
  · have hC := w459661 w394419 hu' hρ
    have hC' := w459661 w394419 hu' w694965
    have e1 := w439126 ((w335294 c).map (w335304 x))
      (((w114471 c).map (w335304 x)).eval ρ)
    have e2 := w439126 ((w335294 c).map (w335304 x))
      (((w114471 c).map (w335304 x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← w690632, ← hD] at e2
    have w018494 : (((w114471 c).map (w335304 x)).eval ρ).coeff 1 =
        (((w114471 c).map (w335304 x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have w800715 : ∀ (a' : 𝒞.θ) (r : WittVector p S), w322904 c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (w335304 x (X (w581720 c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((w114471 c).map (w335304 x)).eval r) := by
      intro a' r
      simp [w322904, w650741, w130527, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine w313138 fun f => w480998 _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (w322904 c x ρ (Sum.inl a')).coeff 1 = (w322904 c x ρ' (Sum.inl a')).coeff 1
        rw [w800715, w800715]
        conv_lhs => rw [w439126]
        conv_rhs => rw [w439126]
        rw [← w690632, w018494, w814017 (Polynomial.derivative _) w690632]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end w439130.w611278
