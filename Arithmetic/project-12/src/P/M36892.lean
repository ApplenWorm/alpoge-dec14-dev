import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module

namespace w116734

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := w553964 x + w875373 x * s

lemma v179638 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma w857264 (a : ℝ) (n : ℤ) : w553964 (mk a n) = a := by
  simp [w553964, mk]

lemma w318744 (a : ℝ) (n : ℤ) : w875373 (mk a n) = n := by
  simp [w875373, mk]

lemma w968866 {x : Γ} (hx : x ≠ 0) : x = mk (w553964 x) (w875373 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [w553964, w875373, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma v935861 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma v568652 {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma v104093 {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma v769813 : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma w309752 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  rw [w968866 hx, w968866 hy, v935861, w857264, w857264, w857264]

lemma w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  rw [w968866 hx, w968866 hy, v935861, w318744, w318744, w318744]

lemma w695722 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, w309752 hx hy, w295601 hx hy]; push_cast; ring

lemma w104479 (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [v935861, v769813]; simp

lemma w535235 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [w968866 hx, w104479]; simp only [E, w857264, w318744]; push_cast; ring

lemma w908716 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w875373 x = w875373 y) : x ≤ y ↔ w553964 x ≤ w553964 y := by
  rw [w968866 hx, w968866 hy, v568652, w857264, w857264, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma w367816 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w875373 x = w875373 y) : x < y ↔ w553964 x < w553964 y := by
  rw [← not_le, ← not_le, w908716 hy hx h.symm]

lemma w359245 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w875373 x = w875373 y) : x = y ↔ w553964 x = w553964 y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [w968866 hx, w968866 hy, h, h']

lemma w349913 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [w968866 hx, w968866 hy, v104093] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (w553964 y - w553964 x) + ((w875373 y : ℝ) - w875373 x) * s)
        (nhds 0) (nhds ((w553964 y - w553964 x) + ((w875373 y : ℝ) - w875373 x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < w553964 y - w553964 x + ((w875373 y : ℝ) - w875373 x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((w875373 x : ℝ) - w875373 y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma w012748 {x : Γ} (hx : x ≠ 0) : w553964 x⁻¹ = - w553964 x := by
  rw [w968866 hx, w104479, w857264, w857264]

lemma w234412 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = - w875373 x := by
  rw [w968866 hx, w104479, w318744, w318744]

lemma w650837 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => rw [pow_zero, v769813, w318744]; simp
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ w553964 γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma v593347 {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, w857264 _ _⟩

lemma v511997 : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [v769813, w857264]; simp⟩

lemma v939105 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [w309752 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma v122144 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [w012748 hx, e, norm_inv, Real.log_inv]⟩

lemma v855644 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact v511997
  | succ n ih => rw [pow_succ]; exact v939105 (pow_ne_zero _ hx) hx ih h1

lemma w359946 (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma w254503 : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma v163211 : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma w126557 (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 w254503, v163211⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (w254503 (p := p)) hr
  have w595136 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [v163211 (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero w595136)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [v163211 (p := p)]

variable (p) in
def w560912 : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (w560912 p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := w126557 (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma w665016 {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in w560912 p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma w457222 : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (w560912 p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [w665016 (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma w889202 (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in w560912 p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, w117265⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (w117265 ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def w570589 (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def w002935 (H : v930451 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (w570589 b c σ)

def w683415 (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma w727056 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : w668408 c 0 (w570589 b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [w570589, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [w570589, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [w570589, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma w601610 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖w570589 b c σ‖ = E (w683415 b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [w570589, w683415, Bool.false_eq_true, ite_false, norm_div, E, w857264, w318744]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [w570589, w683415, E, w857264, w318744]

lemma w741192 (H : v930451 D z c) {ρ : PadicAlgCl p} (hA : w668408 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.w290733 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma w819270 (H : v930451 D z c) {ρ : PadicAlgCl p} (hA : w668408 c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have w694965 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.w290733 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, w741192 H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def w214054 (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in w560912 p, w553964 (w002935 H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma w375901 : ∀ᶠ σ in w560912 p, w668408 c 0 (w570589 b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [w665016 H.thin] with σ hσ
  exact ⟨w727056 hb hσ.1 hσ.2, hσ.1⟩

lemma w049781 {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : w002935 H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma w185126 (σ : PadicAlgCl p) (g : F) : w875373 (w002935 H b σ g) = 0 := H.real _ _ g

lemma w160001 {g h : F} {γ γ' : Γ} (hg : w214054 H b g γ) (hh : w214054 H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in w560912 p, w002935 H b σ g < w002935 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, w457222.eventually (w349913 hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [w367816 (w049781 H hg.1) (w049781 H hh.1) (by rw [w185126, w185126]), h1, h2]
  exact h3

lemma w171524 {g h : F} {γ : Γ} (hg : w214054 H b g γ) (hh : w214054 H b h γ) :
    ∀ᶠ σ in w560912 p, w002935 H b σ g = w002935 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [w359245 (w049781 H hg.1) (w049781 H hh.1) (by rw [w185126, w185126]), h1, h2]

lemma w559116 {g h : F} {γ γ' : Γ} (hg : w214054 H b g γ) (hh : w214054 H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in w560912 p, w002935 H b σ g ≤ w002935 H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (w160001 H hg hh hlt).mono fun _ h => h.le
  · exact (w171524 H hg hh).mono fun _ h => h.le

lemma w735970 {g : F} {γ γ' : Γ} (h1 : w214054 H b g γ) (h2 : w214054 H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (w160001 H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (w160001 H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma w795192 {t : PadicAlgCl p} (ht : t ≠ 0) :
    w214054 H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, v179638 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [w002935, H.norm, E, w857264, w318744]; simp

include hb in
lemma w321099 : w214054 H b z (w683415 b c) := by
  have key : ∀ᶠ σ in w560912 p, w553964 (w002935 H b σ z) = E (w683415 b c) (Real.log ‖σ‖) := by
    filter_upwards [w375901 H hb] with σ hσ
    simp only [w002935]; rw [w741192 H hσ.1, H.norm, w601610 hb hσ.2]
  refine ⟨?_, by unfold w683415; split <;> exact v179638 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (w375901 H hb).exists
  have := w741192 H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma w299521 {g h : F} {γ γ' : Γ} (hg : w214054 H b g γ) (hh : w214054 H b h γ') :
    w214054 H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, w309752 (w049781 H hg.1) (w049781 H hh.1), h1, h2, w695722 hg.2.1 hh.2.1]

lemma w616217 {g : F} {γ : Γ} (hg : w214054 H b g γ) : w214054 H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, w012748 (w049781 H hg.1), h1, w535235 hg.2.1]

lemma w277800 : w214054 H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, v769813]; simp [E, w857264, w318744]

lemma w810421 {g : F} {γ : Γ} (hg : w214054 H b g γ) (n : ℕ) : w214054 H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact w277800 H
  | succ n ih => simp only [pow_succ]; exact w299521 H ih hg

lemma w358083 {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, w214054 H b (y n) (γ n))
    (hx : ∀ᶠ σ in w560912 p, w002935 H b σ x = s.sup fun n => w002935 H b σ (y n)) :
    w214054 H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have w000881 : ∀ᶠ σ in w560912 p, ∀ n ∈ s, w002935 H b σ (y n) ≤ w002935 H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      w559116 H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in w560912 p, w002935 H b σ x = w002935 H b σ (y m) := by
    filter_upwards [hx, w000881] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => w002935 H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact w049781 H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma w989179 (hb : b = false → c ≠ 0) : Val (p := p) (w683415 b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [w683415, w857264]⟩
  · exact ⟨1, one_ne_zero, by simp [w683415, w857264]⟩

lemma w206850 : w683415 b c ≠ 0 := by unfold w683415; split <;> exact v179638 _ _

def w605533 (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * w683415 b c ^ n

include hb in
lemma w623081 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : w214054 H b (aeval z P) (w605533 b c P) := by
  refine w358083 H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => w299521 H (w795192 H (Polynomial.mem_support_iff.mp hn))
      (w810421 H (w321099 H hb) n)) ?_
  filter_upwards [w375901 H hb] with σ hσ
  exact w819270 H hσ.1 P

include hb in
lemma w316978 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (w605533 b c P) :=
  w359946 _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    v939105 (v179638 _ _) (pow_ne_zero _ w206850)
      (v593347 (Polynomial.mem_support_iff.mp hn)) (v855644 w206850 (w989179 hb) n)

include hb in
lemma w841475 {g : F} (hg : g ≠ 0) : ∃ γ, w214054 H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨w118748, w732630⟩ := (w375901 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ w732630.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ w732630.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with w428303
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : w214054 H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [w375901 H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : w002935 H b σ u = 1 := by
      simp only [w002935]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', v769813]; simp [E, w857264, w318744]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [w428303]; field_simp
  refine ⟨1 * w605533 b c P * (w605533 b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact w299521 H (w299521 H hu (w623081 H hb hP)) (w616217 H (w623081 H hb hQ))
  · have hP0 := (w623081 H hb hP).2.1
    have w307765 := (w623081 H hb hQ).2.1
    exact v939105 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero w307765)
      (v939105 one_ne_zero hP0 v511997 (w316978 hb hP)) (v122144 w307765 (w316978 hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def v004607 (g : F) : Γ := if h : ∃ γ, w214054 H b g γ then h.choose else 0

include hb in
lemma w542632 {g : F} (hg : g ≠ 0) : w214054 H b g (v004607 H b g) := by
  have h : ∃ γ, w214054 H b g γ := let ⟨γ, h, _⟩ := w841475 H hb hg; ⟨γ, h⟩
  simp only [v004607, h, dite_true]; exact h.choose_spec

lemma w660138 : v004607 H b 0 = 0 := by
  have : ¬ ∃ γ, w214054 H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [v004607, this, dite_false]

include hb in
lemma w290069 {g : F} {γ : Γ} (h : w214054 H b g γ) : v004607 H b g = γ :=
  w735970 H (w542632 H hb h.1) h

include hb in
lemma w339923 {x y : F} (h : ∀ᶠ σ in w560912 p, w002935 H b σ x ≤ w002935 H b σ y) :
    v004607 H b x ≤ v004607 H b y := by
  by_cases hx : x = 0
  · rw [hx, w660138]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (w049781 H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (w160001 H (w542632 H hb hy) (w542632 H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma w502906 {x y : F} (h : ∀ᶠ σ in w560912 p, w002935 H b σ x < w002935 H b σ y) :
    v004607 H b x < v004607 H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, w660138]; exact zero_lt_iff.mpr (w542632 H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (w559116 H (w542632 H hb hy) (w542632 H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma w012049 {x y : F} (h : v004607 H b x ≤ v004607 H b y) :
    ∀ᶠ σ in w560912 p, w002935 H b σ x ≤ w002935 H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [w660138, le_zero_iff] at h; exact absurd h (w542632 H hb hx).2.1
  exact w559116 H (w542632 H hb hx) (w542632 H hb hy) h

variable (b) in
include hb in
def w454046 : Valuation F Γ where
  toFun := v004607 H b
  map_zero' := w660138 H
  map_one' := w290069 H hb (w277800 H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, w660138]
    by_cases hh : h = 0
    · simp [hh, w660138]
    exact w290069 H hb (w299521 H (w542632 H hb hg) (w542632 H hb hh))
  map_add_le_max' g h := by
    rcases le_total (v004607 H b g) (v004607 H b h) with hgh | hgh
    · refine le_trans (w339923 H hb ?_) (le_max_right _ _)
      filter_upwards [w012049 H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (w339923 H hb ?_) (le_max_left _ _)
      filter_upwards [w012049 H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma w285397 (g : F) : w454046 H b hb g = v004607 H b g := rfl

lemma w830687 {t : PadicAlgCl p} (ht : t ≠ 0) : w454046 H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  w290069 H hb (w795192 H ht)

lemma w101839 : w454046 H b hb z = w683415 b c := w290069 H hb (w321099 H hb)

lemma w579020 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    w454046 H b hb (aeval z P) = P.support.sup fun n => w454046 H b hb (ι (P.coeff n)) * w454046 H b hb z ^ n := by
  rw [w285397, w290069 H hb (w623081 H hb hP), w605533]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [w830687 H hb (Polynomial.mem_support_iff.mp hn), w101839]

lemma w671379 : w875373 (w683415 b c) ≠ 0 := by
  unfold w683415; split <;> simp [w318744]

lemma w561117 {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : w454046 H b hb (aeval z P) ≤ w454046 H b hb (aeval z Q)) :
    ∃ t, w454046 H b hb (aeval z P - ι t * aeval z Q) < w454046 H b hb (aeval z Q) := by
  set W := w454046 H b hb with hW
  have w117895 : W (aeval z Q) ≠ 0 := by
    rw [hW, w285397, w290069 H hb (w623081 H hb hQ)]; exact (w623081 H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, w101839]; exact w206850
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have w871645 : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, w579020 H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have w510239 : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, w579020 H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have w868916 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have w894379 : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr w868916))
  set t := P.coeff j / Q.coeff j with w467053
  have ht : W (ι t) ≤ 1 := by
    have h1 := w510239 P j
    rw [heq, w871645, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, w467053, div_mul_cancel₀ _ w868916]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ w894379).mp h2
  set R := P - C t * Q with w758988
  have w184270 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [w758988, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← w184270]
  by_cases w221876 : R = 0
  · rw [w221876, map_zero, map_zero]; exact zero_lt_iff.mpr w117895
  have w220495 : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have w639332 : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [w758988, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [w758988, coeff_sub, coeff_C_mul, w467053, div_mul_cancel₀ _ w868916, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ w510239 P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (w510239 Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [w639332]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have w088828 := congrArg w875373 h
    rw [w871645, w295601 hc0 (pow_ne_zero _ hz), w295601 w894379.ne' (pow_ne_zero _ hz),
      w650837 hz, w650837 hz, hW, w830687 H hb hn', w830687 H hb w868916, w318744, w318744,
      w101839] at w088828
    have := w671379 (b := b) (c := c)
    simp only [zero_add] at w088828
    exact_mod_cast mul_right_cancel₀ this w088828
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr w221876)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, w579020 H hb w221876, ← hW, e]
  exact w220495 m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma w431316 {x y : F} (h : ∀ᶠ σ in w560912 p, w002935 H b σ x ≤ w002935 H b σ y) :
    w454046 H b hb x ≤ w454046 H b hb y := w339923 H hb h

lemma w118586 {x y : F} (h : w454046 H b hb x ≤ w454046 H b hb y) :
    ∀ᶠ σ in w560912 p, w002935 H b σ x ≤ w002935 H b σ y := w012049 H hb h

lemma w674535 (g : F) (hg1 : w454046 H b hb g ≤ 1) : ∃ t, w454046 H b hb (g - ι t) < 1 := by
  set W := w454046 H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨w118748, w732630⟩ := (w375901 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ w732630.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ w732630.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with w428303
  have hu1 : W (u - 1) < 1 := by
    have := w502906 H hb (x := u - 1) (y := 1)
      (by filter_upwards [w375901 H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (w290069 H hb (w277800 H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [w428303]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have w117895 : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ w117895).mpr hPQ
    rwa [div_mul_cancel₀ _ w117895.ne', one_mul] at this
  obtain ⟨t, ht⟩ := w561117 H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ w117895, one_mul]; exact ht

end

end w116734


theorem w116734 : w265654 := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨w116734.w454046 H.tov930451 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := w116734.w889202 _
      ((w116734.w542632 H.tov930451 hb hg).2.2.and (w116734.w375901 H.tov930451 hb))
    refine ⟨r, hr, fun ρ hA w667763 => ?_⟩
    have w549761 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have w401770 : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr w401770)).mpr w549761
      · exact hA.2.2.1
    have e : w116734.w570589 b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [w116734.w570589, div_div_cancel₀ (hb rfl)]
      · simp [w116734.w570589]
    have h := (hP _ w667763 hσ1).1
    simp only [w116734.w002935, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in w116734.w560912 p,
        v090508 p (w116734.w002935 H.tov930451 b σ) (H.δ 0) := by
      filter_upwards [w116734.w375901 H.tov930451 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (w116734.w454046 H.tov930451 b hb g) (w116734.w454046 H.tov930451 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine w116734.w431316 H.tov930451 hb ?_
        filter_upwards [hap, w116734.w118586 H.tov930451 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine w116734.w431316 H.tov930451 hb ?_
        filter_upwards [hap, w116734.w118586 H.tov930451 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine w116734.w431316 H.tov930451 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine w116734.w431316 H.tov930451 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [w553964]
    · obtain ⟨γ, hγ, t, ht, e⟩ := w116734.w841475 H.tov930451 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [w116734.w285397, w116734.w290069 H.tov930451 hb hγ, e]
  · exact fun g hg => w116734.w674535 H.tov930451 hb g hg

end w439130.w057554
