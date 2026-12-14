module
public import P.M26525
public import P.M91723
public import P.M81607

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w641021 w439130.V.w159965

namespace w867590
variable {t : ℕ}

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

variable (t) in
def w146250 (a : Fin t) : (w747048 t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (w747048 t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem w109212 (a : Fin t) :
    (w146250 t a : w747048 t) = algebraMap (MvPolynomial (Fin t) ℚ) (w747048 t) (X a) := rfl

variable (t) in
def w970381 : Fin (t + t + 1) → w747048 t := v812463 (w146250 t)

variable (t) in
def w686695 : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem w391524 {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (w686695 t l)) = (∏ i, (w i : L)) • v812463 w := by
  refine w903803 ?_ (fun i => ?_) fun i => ?_
  · simp [w686695, map_prod]
  · rw [Pi.smul_apply, w160277, smul_eq_mul]
    simp [w686695, w487240, map_prod, mul_comm]
  · rw [Pi.smul_apply, w784097, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [w686695, w522378, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem w650992 {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (w970381 t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (v812463 w) q = 0 := by
  have hM : aeval (w686695 t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (w747048 t))).1 ?_
    have h1 := comp_aeval_apply (w686695 t) (IsScalarTower.toAlgHom ℚ _ (w747048 t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (w747048 t) p =
        aeval (fun i => (w146250 t i : w747048 t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [w391524, w465852 hq, ← w970381, h, mul_zero]
  have h3 := comp_aeval_apply (w686695 t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, w391524, w465852 hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem w715765 (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (w747048 t) p ∈
      IntermediateField.adjoin ℚ (Set.range (w970381 t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨w487240 i, by simp [w970381, w109212]⟩)

variable (t) in
theorem w994200 : (w382262 ℚ t).v079265 0 (w970381 t) := by
  refine ⟨(w958242 (k := ℚ)).2 ⟨rfl, w568914 _, w301749 _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (w715765 p) (w715765 q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (w922182 P).w317189 (w473788.v294081.w627354 P)
    rw [hu, w465852 hq, w650992 hq h, mul_zero]

variable (t) in
def w285940 (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (w487240 a) + X (w522378 a) - X 0 - X 0

theorem w113761 (a : Fin t) : (w285940 t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem w714442 {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (v812463 w) (w285940 t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (v812463 w) (w285940 t a) := by
    simp only [w285940, map_add, map_sub, aeval_X, w160277, w784097, w568914]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem w097727 : (w382262 ℚ 2).w289368 (w747048 2) (w285940 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (w958242 (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := w009184 he h0
  have hw := w714442 hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (v812463 w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : v812463 w l = 1 := by
      rcases w327419 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (v812463 w))) :=
    (IntermediateField.adjoin ℚ (Set.range (v812463 w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (v812463 w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have w415551 : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [w415551]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (w146250 2 i : w747048 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (w747048 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def w068485 (a : Fin t) : Derivation ℚ (w747048 t) (w747048 t) :=
  (w146250 t a : w747048 t) • w196163 t a

theorem w546171 (a : Fin t) : w068485 t a (w146250 t a) = w146250 t a := by
  rw [w068485, Derivation.smul_apply, w109212, w818083, if_pos rfl, smul_eq_mul, mul_one]

theorem w085091 (a : Fin t) :
    w068485 t a (w146250 t a : w747048 t)⁻¹ = -(w146250 t a : w747048 t)⁻¹ := by
  have h0 := (w146250 t a).ne_zero
  rw [Derivation.leibniz_inv, w546171, smul_eq_mul]
  field_simp

theorem w816585 (a a' : Fin t) :
    (w382262 ℚ t).v080867 a' 0 (w970381 t) (w068485 t a) ∈ (algebraMap ℚ (w747048 t)).range := by
  rw [w970381, w765397, w068485, Derivation.smul_apply]
  simp only [w109212, w818083, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← w109212, inv_mul_cancel₀ (w146250 t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem w699915 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra w713276
  push_neg at w713276
  have w220495 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := w220495 c₀ f (w713276 0)
  have h1 := w220495 c₁ (D f) (w713276 1)
  have h2 := w220495 c₂ (D (D f)) (w713276 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w146985 (O : ValuationSubring (w747048 t)) (hO : ∀ c : ℚ, algebraMap ℚ (w747048 t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = w487240 a ∨ b = w522378 a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (w068485 t a)).foldr (fun D g => D g)
      (aeval (fun l => w970381 t l / w970381 t b) (w285940 t a))) := by
  set P := (w146250 t a : w747048 t)
  have hP0 : P ≠ 0 := (w146250 t a).ne_zero
  have hP : w068485 t a P = P := w546171 a
  have hQ : w068485 t a P⁻¹ = -P⁻¹ := w085091 a
  have hf : aeval (fun l => w970381 t l / w970381 t b) (w285940 t a) =
      P / w970381 t b + P⁻¹ / w970381 t b - 1 / w970381 t b - 1 / w970381 t b := by
    simp only [w285940, map_add, map_sub, aeval_X, w970381, w160277, w784097, w568914]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => w970381 t l / w970381 t 0) (w285940 t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, w970381, w568914, div_one, div_one, div_one]
    rw [hf']
    refine w699915 O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => w970381 t l / w970381 t (w487240 a)) (w285940 t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, w970381, w160277, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine w699915 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => w970381 t l / w970381 t (w522378 a)) (w285940 t a) =
        P * P + 1 - P - P := by
      rw [hf, w970381, w784097, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine w699915 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem w574981 [NeZero t] : (w382262 ℚ t).w524619 0 (w970381 t) (w285940 t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = w487240 a ∨ b = w522378 a := by
    rcases w327419 b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := w146985 O hO a hb
  exact ⟨a, List.replicate n (w068485 t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ w816585 a a', hn⟩

end w867590

open w867590 in
theorem w286297 : ∃ ξ : Fin (2 + 2 + 1) → w747048 2, (w382262 ℚ 2).v079265 0 ξ ∧
    (∀ a, (w285940 2 a).IsHomogeneous 1) ∧ (w382262 ℚ 2).w289368 (w747048 2) (w285940 2) ∧
    (w382262 ℚ 2).w524619 0 ξ (w285940 2) :=
  ⟨w970381 2, w994200 2, w113761, w097727, w574981⟩

end w387988.w430892
