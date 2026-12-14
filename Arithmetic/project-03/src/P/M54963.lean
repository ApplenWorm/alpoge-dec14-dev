module
public import P.M96589
public import P.M34917
public import P.M25435

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def w053054 (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def w691071 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem w516414 (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (w691071 D n c) = ∑ t, c t • w053054 D n u v t := by
  simp only [w691071, w053054, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem w636214 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (w691071 D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem w300140 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : w856334 D (w691071 D n c) := by
  refine w856334.v078602 _ fun t _ => ?_
  split_ifs with ht
  · refine ((w030161 (natDegree_C_mul_X_pow_le _ _)).mul (w914944.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem w002095 {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : w856334 D q) :
    q = w691071 D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.w568967 j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [w691071, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem w042104 {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace w194980

variable {g d : ℕ} {X : w194980 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev w901894 (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def w185493 (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : w901894 g k → X.K :=
  Sum.elim
    (fun t => w053054 _ _ (w125730 (w816767 e la)) (w949413 (w816767 e la)) t /
      aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(w053054 _ _ (w125730 (w816767 e la')) (w949413 (w816767 e la')) t *
      (w093574 X.F X.x (w125730 (w816767 e la')) / w093574 X.F X.x (w125730 (w816767 e la))) ^ k /
      aevalAeval (w125730 (w816767 e la')) (w949413 (w816767 e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem w586628 (hg : 2 ≤ g) (h : X.w889952 e la G) (h' : X.w889952 e la' G')
    (hcov : X.v665085 e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → w901894 g k → X.F)
    (hz : ∀ c, ∑ i, c i • w185493 e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • w185493 e la la' G G' k (Sum.inl t)) *
      w093574 X.F X.x (w125730 (w816767 e la)) ^ k) = X.w404988 k := by
  obtain ⟨-, hY, hD⟩ := h.v915263
  obtain ⟨-, hY', hD'⟩ := h'.v915263
  let Φ : (w901894 g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : w901894 g k)).smulRight
    (w185493 e la la' G G' k (Sum.inl t) * w093574 X.F X.x (w125730 (w816767 e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • w185493 e la la' G G' k (Sum.inl t)) *
      w093574 X.F X.x (w125730 (w816767 e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : w901894 g k → X.F, ∑ t, c (Sum.inr t) • w185493 e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • w053054 _ _ (w125730 (w816767 e la')) (w949413 (w816767 e la')) t) *
        (w093574 X.F X.x (w125730 (w816767 e la')) / w093574 X.F X.x (w125730 (w816767 e la))) ^ k /
        aevalAeval (w125730 (w816767 e la')) (w949413 (w816767 e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [w185493, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : w901894 g k → X.F, ∑ i, c i • w185493 e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • w185493 e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • w053054 _ _ (w125730 (w816767 e la')) (w949413 (w816767 e la')) t) *
        (w093574 X.F X.x (w125730 (w816767 e la')) / w093574 X.F X.x (w125730 (w816767 e la))) ^ k /
        aevalAeval (w125730 (w816767 e la')) (w949413 (w816767 e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : w901894 g k → X.F, ∑ t, c (Sum.inl t) • w185493 e la la' G G' k (Sum.inl t) =
      aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (w691071 _ _ fun t => c (Sum.inl t)) /
        aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [w185493, Sum.elim_inl, w516414, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.w383416 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G k (Φ c)
      (w691071 _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨w636214 _ _ _, w300140 _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • w185493 e la la' G G' k i = 0 →
      X.w383416 (w125730 (w816767 e la')) (w949413 (w816767 e la')) G' k (Φ c)
        (w691071 _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨w636214 _ _ _, w300140 _ _ _, by
      rw [hΦ, (hrel c).1 hc, w516414]
      simp only [div_pow]
      field_simp⟩
  have w477261 : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • w185493 e la la' G G' k (Sum.inl t)) *
      w093574 X.F X.x (w125730 (w816767 e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [w477261]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact w735674 h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.w549917 hg hk hs
  obtain ⟨N', hN'⟩ := h'.w549917 hg hk hs
  let c : w901894 g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (w691071 _ _ fun t => c (Sum.inl t)) =
      aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) N := by
    rw [w002095 (q := N) hN.degree_lt hN.w641877]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • w053054 _ _ (w125730 (w816767 e la')) (w949413 (w816767 e la')) t =
      aevalAeval (w125730 (w816767 e la')) (w949413 (w816767 e la')) N' := by
    rw [w002095 (q := N') hN'.degree_lt hN'.w641877, w516414]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have w570428 := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, w570428]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end w194980

namespace w179269

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem w718711 {ι : Type} [Fintype ι] (c : ι → w314732 F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ w179269 F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ w179269 F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => v944768 (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end w179269

end w439130.w250134
