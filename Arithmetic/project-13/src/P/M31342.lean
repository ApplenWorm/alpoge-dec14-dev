import P.M90124

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

section w126309

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def w728059 (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma w489142 {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma w611540 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : w728059 u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma w124133 (t : φ →₀ ℕ) : w728059 u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma w351217 {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : w728059 u P t)
    (hQ : w728059 u Q s) :
    w728059 u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by
    rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q *
      (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact w489142 u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact w489142 u (w611540 u hQ) hP γ h

private lemma w436146 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : w728059 u P t) (k : ℕ) :
    w728059 u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact w351217 u ih h

private lemma w117998 (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, w728059 u (G v) (t v)) : w728059 u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w351217 u (w436146 u (h v) (e v)) ih

private lemma w394744 {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end w126309

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def w608738 (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def w407233 (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev w936344 (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma w635398 (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    w407233 a e β w = e w * a w + β w := by
  classical
  simp [w407233, Finsupp.single_apply]

private lemma w451318 {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : w407233 a e β = w407233 a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [w635398] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have w865760 : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨w865760, ?_⟩
    rw [w865760] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma w041499 (hG : w755146 u a g G) (e β : φ →₀ ℕ) :
    w728059 u (w608738 G e β) (w407233 a e β) := by
  refine w351217 u (w117998 u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (w124133 u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma w461771 (e β : φ →₀ ℕ) (v : φ) :
    w608738 G (e + Finsupp.single v 1) β = w608738 G e β * G v := by
  classical
  have w573381 : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [w608738, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, w573381]
  ring

private lemma w078555 {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    w608738 G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, w573381⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) w573381).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [w608738, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma w370368 (hG : w755146 u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : w936344 a => w608738 G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B
          (Set.range fun p : w936344 a => w608738 G p.1.1 p.1.2) from
    w394744 fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ w104049
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : w407233 a e β = γ :=
    Finsupp.ext fun v => by simp [w635398, e, β, Nat.div_add_mod']
  have hmem : w608738 G e β ∈ Submodule.span B
      (Set.range fun p : w936344 a => w608738 G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have w800715 : w608738 G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : w936344 a => w608738 G p.1.1 p.1.2) := by
    refine w394744 fun δ hδ => ?_
    have w472162 := w041499 u hG e β δ (by rwa [htop])
    rw [htop, w104049] at w472162
    exact ih _ w472162 δ rfl
  simpa using Submodule.sub_mem _ hmem w800715

private lemma w600160 (hG : w755146 u a g G) :
    LinearIndependent B fun p : w936344 a => w608738 G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra w713276
  push Not at w713276
  obtain ⟨i, his, hci⟩ := w713276
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : w936344 a => weight u (w407233 a i.1.1 i.1.2))
        ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : w936344 a,
      weight u (w407233 a i.1.1 i.1.2) ≤ weight u (w407233 a j.1.1 j.1.2) →
      (w608738 G i.1.1 i.1.2).coeff (w407233 a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have w800715 : (w608738 G i.1.1 i.1.2 - monomial (w407233 a i.1.1 i.1.2) 1).coeff
        (w407233 a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (w041499 u hG _ _ _
          (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at w800715
    rw [w800715]
    by_cases hij : i = j
    · subst hij
      simp
    · have w713276 : w407233 a i.1.1 i.1.2 ≠ w407233 a j.1.1 j.1.2 := fun heq => by
        have := w451318 i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, w713276]
  have hc : (∑ i ∈ s, c i • w608738 G i.1.1 i.1.2).coeff (w407233 a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (w407233 a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem w877589 : w784897 := by
  intro φ B _ _ u a g G hG F
  classical
  let b : w936344 a → MvPolynomial φ B := fun p => w608738 G p.1.1 p.1.2
  let s₀ : Set (w936344 a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (w600160 u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := w370368 u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have w046396 : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show w608738 G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [w608738, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have w191470 : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) →
      R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => w394744 fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, w608738]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact w078555 (G := G) hp p.1.2
  have w112245 : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (w370368 u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact w461771 _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => w046396 hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, w736285⟩
    have w164261 : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := w112245 _ (by
      have := I.sub_mem w164261 w736285
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (w191470 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma w992772 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ}
    {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma w279708 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : w635421 w u F y) (hF' : w635421 w u F' y) : w635421 w u (F + F') y := by
  classical
  intro β i m hm
  have w081924 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [w081924] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma w379485 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : w635421 w u F y) : w635421 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma w580512 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    w635421 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def w623643 (w : σ → ℕ) (u a : φ → ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ w635421 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma w749699 : w623643 w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma w623643.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : w623643 w u a G y F) (hF' : w623643 w u a G y F') :
        w623643 w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, w736285, w163894⟩ := hF
  obtain ⟨R', hR', w671410, w464011⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, w279708 w163894 w464011⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem w736285 w671410

private lemma w623643.v480196 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : w623643 w u a G y F) : w623643 w u a G y (-F) := by
  obtain ⟨R, hR, w736285, w163894⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, w379485 w163894⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem w736285

private lemma w623643.w904060 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : w623643 w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) :
        w623643 w u a G y F := by
  obtain ⟨R, hR, w736285, w163894⟩ := hF'
  refine ⟨R, hR, ?_, w163894⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h w736285

private lemma w795518 {ι : Type} (s : Finset ι)
    (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, w623643 w u a G y (F i)) : w623643 w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => w623643.add) w749699 hF

private lemma w044574 {g : ℕ} (hG : w755146 u a g G)
    (w048693 : ∀ v, w635421 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) →
          w623643 w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c w526626 hc
  by_cases w046396 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, w580512 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact w046396
  push Not at w046396
  obtain ⟨v, w573381⟩ := w046396
  obtain ⟨hav, w800715⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr w573381)).symm
  have w869157 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support,
      monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : w623643 w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine w795518 _ _ fun γ hγ => ?_
    have w167722 := w800715 γ hγ
    have w713276 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at w167722
      exact lt_irrefl _ w167722
    have w487339 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, w713276]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← w526626, map_add, w869157]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := w992772 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := w048693 v γ k m₂ (w487339 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.v480196.w904060 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem w934703 : w708594 := by
  intro σ φ K _ _ w u a g y G F hG w048693 hF
  classical
  rw [as_sum F]
  exact w795518 _ _ fun β _ => w044574 hG w048693 _ β _ rfl fun i m hm =>
      hF β i m hm

end w439130.w846084

end

end
