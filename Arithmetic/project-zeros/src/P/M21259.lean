module
public import P.M57794
public import P.M26214
public import P.M85138
public import P.M19127
public import P.M47497

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466

namespace w280547

variable {L : Type} [Field L] [NumberField L]

theorem w517661 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem w127020 : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def w366165 (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem w423414 : w366165 (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [w127020]
  · simp [NumberField.house]

theorem w097281 {c H : ℝ} {F : (𝓞 L)[X]} (hF : w366165 c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    w366165 (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem w400600 {c H : ℝ} {F : (𝓞 L)[X]} (hF : w366165 c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    w366165 ((2 * H) ^ n * c) (w904492.w881701 g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := w097281 ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : w904492.w881701 g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (w904492.w881701 g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end w280547

namespace w280547

theorem w090501 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w769242 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    w904492.w165934 Q n n * w904492.w165934 R n n = w904492.w165934 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, w904492.w165934]
  rw [w090501 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem w538107 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], w904492.w165934 Q n n * w904492.w165934 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [w769242]
  have w894379 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [w904492.w165934, Matrix.one_apply]
  rw [w894379, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def w683382 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem w687994 (f g : Fin k → Matrix (Fin m) (Fin m) L) : w683382 f * w683382 g = w683382 fun v => f v * g v := by
  ext p p'
  simp only [w683382, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem w051372 : w683382 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [w683382, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end w280547

namespace w280547

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w130522 (E : h.w555175 k) (v : Fin k) : (E.w858857 v)⁻¹ = (E.w858857 v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem w824812 (E : h.w555175 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.w858857 v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem w287721 (E : h.w555175 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.w858857 v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [w130522, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [w517661, w824812]

theorem w735594 (E : h.w555175 k) (b : ℕ) (s : Finset (Fin k)) :
    w366165 ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, w282760 E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using w423414 (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := w400600 ih (g := E.w858857 a) (i := 0) (fun j => w824812 E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem w051915 (E : h.w555175 k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem w472130 (E : h.w555175 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (w779527 k b)) :
    NumberField.house (algebraMap (𝓞 L) L (v042171 E b p j)) ≤ (2 * (E.H : ℝ)) ^ w779527 k b := by
  have h1 := w400600 (w423414 (L := L)) (g := (E.w858857 p.1)⁻¹) (i := 1)
    (fun j => w287721 E p.1 1 j) (w779527 k b - 1 - j)
  have h2 := w400600 h1 (g := (E.w858857 p.1)⁻¹) (i := 0) (fun j => w287721 E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (w051915 E) ?_)
  have := j.2; omega

theorem w277916 (E : h.w555175 k) (b : ℕ) (r : Fin (w779527 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (v024928 E b r p)) ≤ (2 * (E.H : ℝ)) ^ w779527 k b := by
  have h0 := w735594 E b (Finset.univ.erase p.1)
  have h1 := w400600 h0 (g := E.w858857 p.1) (i := 1) (fun j => w824812 E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := w400600 h1 (g := E.w858857 p.1) (i := 0) (fun j => w824812 E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (w051915 E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold w779527; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem w634196 (E : h.w555175 k) (b : ℕ) :
    (w902066.w289933 E b).map (algebraMap (𝓞 L) L) =
      w683382 fun v => w904492.w165934 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [w902066.w289933, w683382, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [w904492.w165934, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem w169323 (E : h.w555175 k) (b : ℕ) :
    (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) =
      w683382 fun v => w904492.w165934 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, w902066.w825689, w634196]

theorem w333260 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    v747052.Sub.map (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) (v515891 h z b) ≤ v515891 h z b := by
  rw [v747052.Sub.w122697, v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885]
  unfold v515891 at hx ⊢
  rw [w904492.w380618] at hx ⊢
  intro p
  rw [w830422]
  have e : (fun _ : Unit => ∑ p', (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact v747052.Sub.v186788.mp hle (hx p')
  · have h0 : (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [w683382, Matrix.of_apply, w904492.w165934]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def v048702 (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (w779527 k b) :=
  finProdFinEquiv.trans (finCongr (by unfold w779527; ring))

theorem v901594 (E : h.w555175 k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, v747052.Sub.map D (v515891 h z b) ≤ v515891 h z b) ∧
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) = 1 := by
  choose R hR using fun v => w538107 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (w902066.w549652 E b v))
    (2 * b)
  refine ⟨w683382 fun v => w904492.w165934 (R v) (2 * b) (2 * b), fun z => w333260 z b R, ?_⟩
  have h1 : (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      ((toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) *
        w683382 fun v => w904492.w165934 (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, w169323, w687994]
    simp only [hR]
    exact w051372
  exact (Matrix.mul_eq_one_comm_of_equiv (v048702 k b)).mp h1

theorem w575798 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem w298536 (E : h.w555175 k) (b : ℕ) (x : Fin (w779527 k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < w779527 k b) :
    v089970 _ (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) x p = v089970 _ (w904492.w741098 (E.g p.1)⁻¹ (w779527 k b)) x ⟨p.2, hp⟩ := by
  rw [w830422, w830422]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, w575798 _ (E.one p.1), ← w904492.w175413.w902598]
  rfl

end w280547

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)
variable {k : ℕ}

theorem w469894 (E : h.w555175 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (w779527 k b)) :
    NumberField.house ((v042171 E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ w779527 k b := by
  simpa using w280547.w472130 E b p j

theorem w246265 (E : h.w555175 k) (b : ℕ) (r : Fin (w779527 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((v024928 E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ w779527 k b := by
  simpa using w280547.w277916 E b r p

theorem w309075 (E : h.w555175 k) (b : ℕ) : Function.Injective (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L).mulVec := by
  obtain ⟨D, -, w039927⟩ := w280547.v901594 E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, w039927] using this

theorem w194251 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    w868153 h E z b = v747052.Sub.map (toF (v024928 E b)) (v515891 h z b) := by
  obtain ⟨D, hD, w039927⟩ := w280547.v901594 E b
  apply le_antisymm
  · calc w868153 h E z b = v747052.Sub.map ((toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L)) (w868153 h E z b) := by
          rw [w039927, v747052.Sub.v117787]
      _ = v747052.Sub.map (toF (v024928 E b)) (v747052.Sub.map D (v747052.Sub.map (toF (v042171 E b)) (w868153 h E z b))) := by
          simp only [v747052.Sub.v708928, Matrix.mul_assoc]
      _ ≤ v747052.Sub.map (toF (v024928 E b)) (v747052.Sub.map D (v515891 h z b)) :=
          v747052.Sub.v146988 _ (v747052.Sub.v146988 _ (v747052.Sub.w122697.mpr le_rfl))
      _ ≤ v747052.Sub.map (toF (v024928 E b)) (v515891 h z b) := v747052.Sub.v146988 _ (hD z)
  · rw [v747052.Sub.w122697]
    unfold w868153
    rw [v747052.Sub.v915491, ← v747052.Sub.w122697, w280547.w169323]
    exact w280547.w333260 z b _

theorem w805038 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, w904492.w327685 (z v) b) :
    w868153 h E z b = ⨅ v, w206966 E z v b (w779527 k b) := by
  have hnd : ∀ v, w206966 E z v b (w779527 k b) = v747052.Sub.v663963 (w904492.w741098 (E.g v)⁻¹ (w779527 k b))
      (w904492.w264436 fun i : Fin (w779527 k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold w206966
    rw [w904492.w942256.w098162 (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (w779527 k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, v747052.Sub.v186788]
    intro x hx
    unfold w868153 v515891 at hx
    rw [v747052.Sub.v205885, w904492.w380618] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [w280547.w298536 E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), v747052.Sub.v909321]
      exact Submodule.mem_top
  · rw [v747052.Sub.v186788]
    intro x hx
    have w573381 : ∀ v, x ∈ (w206966 E z v b (w779527 k b)).1 := fun v => v747052.Sub.v186788.mp (iInf_le _ v) hx
    unfold w868153 v515891
    rw [v747052.Sub.v205885, w904492.w380618]
    intro p
    have hp : (p.2 : ℕ) < w779527 k b := by
      have := p.2.2; have := p.1.2; unfold w779527; nlinarith
    have h3 := w573381 p.1
    rw [hnd, v747052.Sub.v205885, w904492.w380618] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [w280547.w298536 E b x p hp]
    simpa using h4

end w920300.v493898.w704916
