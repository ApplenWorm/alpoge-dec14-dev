import P.M36312
import P.M24622

noncomputable section
namespace w439130.w906888.w959244
open NumberField Module MvPolynomial Finset w439130.w906888

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

theorem w711052 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem w448137 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem w199223 (m : ℕ) (f : MvPolynomial (Fin r) R) : w923389 m f f := fun _ _ => rfl

theorem w934898 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : w923389 m f g) : w923389 m g f :=
  fun κ hκ => (h κ hκ).symm

theorem w404447 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : w923389 m f g)
    (h' : w923389 m g k) : w923389 m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem w999739 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : w923389 m f f')
    (hg : w923389 m g g') : w923389 m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem w439182 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : w923389 m f f')
    (hg : w923389 m g g') : w923389 m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem w917995 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : w923389 m f f') (k : ℕ) :
    w923389 m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact w199223 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact w439182 ih hf

theorem w445517 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, w923389 m (f i) (f' i)) : w923389 m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w199223 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact w439182 (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem w906293 {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, w923389 m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    w923389 m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact w199223 m _
  | add p q hp hq => rw [map_add, map_add]; exact w999739 hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact w439182 hp (h n)

theorem w632760 {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : w923389 a f 0)
    (hg : w923389 b g 0) : w923389 (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, w711052]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have w795580 : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, w711052, zero_mul]
  · rw [hg _ (by omega), w711052, mul_zero]

theorem w546620 {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : w923389 a f 0)
    (hab : b ≤ a) : w923389 b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem w481514 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    w923389 m f g ↔ w923389 m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [w448137, h κ hκ, sub_self, w711052]
  · intro h κ hκ; have := h κ hκ; rw [w448137, w711052, sub_eq_zero] at this; exact this

theorem w875888 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : w923389 m f 0) :
    w923389 m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, w923389 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, w711052]
  have w462571 : ∀ i k, w923389 k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact w632760 ih (h1 i)
  have w728137 : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      w923389 (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact w632760 (w462571 a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, w923389 m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      w923389 m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := w999739 (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have w795580 : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), w711052])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, w728137 κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem w935829 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : w923389 m f g) :
    w923389 m (aeval Φ f) (aeval Φ g) := by
  rw [w481514, ← map_sub]; exact w875888 hΦ (w481514.1 h)

theorem w883025 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : w923389 m f g) : w923389 m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem w359670 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem w611350 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : w521411 m Φ G) :
    w521411 m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, w923389 m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := w883025 φ (h.2 (X i)).1
      rwa [aeval_X, w359670, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact w199223 m _
    | add p q hp hq => rw [map_add, map_add]; exact w999739 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact w439182 hp (hX n)
  · have hX : ∀ i, w923389 m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := w883025 φ (h.2 (X i)).2
      rwa [aeval_X, w359670, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact w199223 m _
    | add p q hp hq => rw [map_add, map_add]; exact w999739 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact w439182 hp (hX n)

end w090445

section w991617
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem w169231 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem w050283 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine w169231 x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem w879285 : house (0 : F) = 0 := by simp [house]

theorem w685759 (x : F) : house (-x) = house x := by simp [house]

theorem w336854 : house (1 : F) ≤ 1 :=
  w169231 1 zero_le_one fun φ => by simp

theorem w443945 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  w169231 _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem w901246 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ w640820 F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, w573381, w337904⟩ :=
    w796002 F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp w573381
  have hμ : 0 ≤ w640820 F := by unfold w640820; positivity
  refine ⟨c, w050283 _ fun w => ?_⟩
  have h := w337904 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ w640820 F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (w881864 w _) hμ)

def w558262 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem w965774 {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ w558262 r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem w384221 (m : ℕ) : ((w558262 r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem w578940 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => w965774 (hs κ hκ)) (w384221 m)

theorem w822197 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    w683979 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold w683979
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, w879285, zero_mul]

theorem w339589 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ w683979 ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem w657677 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ w683979 ℓ η := by
  classical
  rw [w822197 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem w485813 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    w683979 ℓ (f + g) ≤ w683979 ℓ f + w683979 ℓ g := by
  classical
  rw [w822197 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    w822197 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    w822197 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem w797481 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : w683979 ℓ (-f) = w683979 ℓ f := by
  unfold w683979
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, w685759]

theorem w344605 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    w683979 ℓ (f - g) ≤ w683979 ℓ f + w683979 ℓ g := by
  rw [sub_eq_add_neg, ← w797481 ℓ g]; exact w485813 ℓ f (-g)

theorem w989170 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w683979 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w683979]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (w485813 ℓ _ _).trans (add_le_add le_rfl ih)

theorem w592446 (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    w683979 ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [w822197 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem w761322 (ℓ : ℝ) (c : F) : w683979 ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := w592446 (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem w072026 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    w683979 ℓ (f * g) ≤ w683979 ℓ f * w683979 ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, w683979 ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (w592446 _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (w989170 _ _ _).trans (sum_le_sum fun p _ =>
          (w989170 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = w683979 ℓ f * w683979 ℓ g := by rw [w683979, w683979, sum_mul_sum]

theorem w189084 (ℓ : ℝ) : w683979 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (w761322 ℓ 1).trans w336854

theorem w986550 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    w683979 ℓ (f ^ k) ≤ w683979 ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact w189084 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w072026 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (w339589 _ _))

theorem w018285 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w683979 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact w189084 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (w072026 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (w339589 _ _))

theorem w876156 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (w795580 : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, w683979 ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    w683979 ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have w220495 : ∀ κ ∈ p.support, w683979 ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (w072026 _ _ _).trans ?_
    refine mul_le_mul ((w761322 _ _).trans (hc κ)) ?_ (w339589 _ _) hc0
    refine (w018285 _ _ _).trans ?_
    calc ∏ i ∈ κ.support, w683979 ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => w339589 _ _) fun i _ =>
            (w986550 _ _ _).trans (pow_le_pow_left₀ (w339589 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (w795580 κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc w683979 ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, w683979 ℓ (aeval y (monomial κ (p.coeff κ))) := w989170 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum w220495
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (w578940 _ w795580) (by positivity)
    _ = _ := by ring

end w991617

end w439130.w906888.w959244
