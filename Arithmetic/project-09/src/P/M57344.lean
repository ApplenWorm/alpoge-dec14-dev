module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755.w071360
open Module w351061 Filter Matrix w439130.V.w564828.v786994 w439130.V.w564828.v131027

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def w146596 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def v757872 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (w146596 v f)⁻¹ a b • v b

theorem w710720 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    w146596 v (Function.update f a g) = (w146596 v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [w146596, Matrix.updateCol_apply]
  · simp [w146596, Matrix.updateCol_apply, Function.update_apply, h]

theorem w139033 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    v757872 v f a g = ∑ b, (w146596 v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (w146596 v f)⁻¹ a b • v b) Finset.univ) g
  simpa [v757872, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem w955606 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (w146596 v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    v757872 v f a g * (w146596 v f).det = g * (w146596 v (Function.update f a g)).det := by
  have hc : ((w146596 v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((w146596 v f).det)⁻¹ * (w146596 v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, w710720]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (w146596 v f)⁻¹ a b * v b g = g * ((w146596 v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [w139033, hs, hc]
  field_simp


theorem w177913 (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    v333374 (D ∘ a) y = D (a 0) (v333374 (D ∘ Fin.tail a) y) := by
  simp [v333374, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem w142392 (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : v333374 (D ∘ a) y = y := by
  simp [v333374]

theorem w673005 (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (w424931 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (v333374 (D ∘ a) x)) ≤ e * max 1 (φ (v333374 (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (v333374 (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [w142392, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [w177913]
    have h1 := w424931 j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (v333374 (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (v333374 (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (v333374 (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (v333374 (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (v333374 (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (v333374 (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem w714034 {q : Nat.Primes} (hna : IsNonarchimedean (v485645 (some q))) {s : ℚ}
    (hs : v485645 (some q) s < 1) : v485645 (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := v485645 (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem w741706 {𝒮 : w192698} (X : w156643 𝒮) (w683356 : w110534) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (w036682 : ∀ g ∈ Φ', X.w806907 i w g →
      v485645 w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ v485645 w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (w722886 : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    v485645 w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (v485645 w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 w722886 ⊢
  have hM : 1 ≤ max 1 (v485645 w t) := le_max_left _ _
  have w245137 : v485645 w t ≤ max 1 (v485645 w t) := le_max_right _ _
  have hM2 : max 1 (v485645 w t) ≤ max 1 (v485645 w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, w557345, h2Φ⟩ := hmem hy
  have w358487 : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := w683356.2.1 q
    have w909545 : ∀ g, v485645 (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.w806907 i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← w683356.1]
      exact h
    rcases lt_trichotomy (v485645 (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := w358487 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : v485645 (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact w714034 hna hlt
      have hk := w036682 (1 + y) (w557345 hne1) (w909545 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := w036682 y hyΦ (w909545 _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have w846707 : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [w358487 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : v485645 (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : v485645 (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact w714034 hna hinv
      have hk := w036682 (1 + y⁻¹) (h2Φ hne1) (w909545 _ hg)
      rw [hg, one_mul] at hk
      rw [w722886 hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := w036682 y hyΦ (fun q hq w880555 => absurd ⟨q, hq, w880555⟩ hw)
    rw [ht] at hk
    calc _ ≤ v485645 w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (w245137.trans hM2) hV'


theorem _root_.w439130.V.w564828.w772755.w896258 : w881289 := by
  intro values w683356 w412403 𝒮 X Φ S r m v hΦ w573381
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, w557112⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => v333374 (v757872 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have w262257 : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have w233430 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have w261227 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, v333374 (v757872 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (w146596 v f)⁻¹,
    ⟨w262257, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (w412403 𝒮 X Φ (Fin r) v r v hΦ w573381 w573381 rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have w469303 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have w552267 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (w146596 v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (w146596 v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact w557112 (Fin r) _
  have w802052 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (v757872 v f a g) * X.ι (w146596 v f).det) =
        𝒮.𝔸.val i (X.ι (v757872 v f a g)) * 𝒮.𝔸.val i (X.ι (w146596 v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (w146596 v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (w146596 v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have w445233 : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have w121947 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (v757872 v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (v757872 v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (v757872 v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, w469303, w552267, w802052, w445233, w121947] with i hvol e0 w469303 w552267 w802052 w445233 w121947
  intro w
  obtain ⟨V, w165578⟩ : ∃ V, v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', w284340⟩ : ∃ V', v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := w165578 ▸ hvol.1 w
  have w908846 : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.w806907 i w (f k)) →
      (Matrix.of fun b a => w581994 X Ψ (w380655 X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [w581994, hf b, w380655]
  have w713276 : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [w165578] at h0
    linarith
  obtain ⟨w085608, w029106⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => v485645 w (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (f b) a).det)
  have w260546 : v485645 w (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (w085608 b) a).det = V := by
    rw [← w165578]; exact w029106
  have w280454 : ∀ k, X.w806907 i w (w085608 k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (w085608 b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [w581994, hk]
    rw [h0, map_zero] at w260546
    linarith
  let w042989 : Fin r → X.K := fun k => w085608 k
  have w802511 : w042989 ∈ P := Fintype.mem_piFinset.2 fun k => (w085608 k).2
  have w771257 : w042989 ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (w085608 k).2
  have w090100 : v485645 w (𝒮.𝔸.val i (X.ι (w146596 v w042989).det)) = V := by
    rw [w552267 w042989 w771257, ← w260546, w908846 Φ w085608 w280454]
  have w241315 : (w146596 v w042989).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at w090100
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.w806907 i w (f k)) → v485645 w (𝒮.𝔸.val i (X.ι (w146596 v f).det)) ≤ V' := by
    intro f hf w741467
    have w715245 : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, w715245 k⟩
    rw [w552267 f hf, ← w908846 Φ' f' w741467, ← w284340]
    exact le_ciSup (f := fun f : Fin r → Φ' => v485645 w (Matrix.of fun b a => w581994 X Φ' (w380655 X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have w528567 : V ≤ V' := by
    rw [← w090100]; exact hle w042989 w771257 w280454
  refine ⟨w042989, fun k => ⟨(w085608 k).2, w280454 k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w241315), ?_⟩
  intro x hx hx1 a
  have w036682 : ∀ b : Fin r, ∀ g ∈ Φ', X.w806907 i w g →
      v485645 w (𝒮.𝔸.val i (X.ι (v757872 v w042989 b g))) * V ≤ v485645 w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have w759487 := congrArg (fun z => v485645 w (𝒮.𝔸.val i (X.ι z))) (w955606 v w042989 w241315 b (w262257 g hg))
    simp only [map_mul] at w759487
    rw [(w802052 w042989 w802511 b g hg).1, (w802052 w042989 w802511 b g hg).2, map_mul, map_mul, w090100] at w759487
    have w974735 : Function.update w042989 b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (w085608 k).2
    have w476085 : ∀ k, X.w806907 i w (Function.update w042989 b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using w280454 k
    rw [w759487]
    exact mul_le_mul_of_nonneg_left (hle _ w974735 w476085) ((v485645 w).nonneg _)
  have w424931 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      v485645 w (𝒮.𝔸.val i (X.ι (v757872 v w042989 b (v333374 (v757872 v w042989 ∘ a) x)))) ≤
        V' / V * max 1 (v485645 w (𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have w315501 := w261227 w042989 w802511 j hj a x hx
    have w722886 : v333374 (v757872 v w042989 ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (v757872 v w042989 b (v333374 (v757872 v w042989 ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (v757872 v w042989 b (1 + (v333374 (v757872 v w042989 ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : v757872 v w042989 b (v333374 (v757872 v w042989 ∘ a) x) = -(v333374 (v757872 v w042989 ∘ a) x) ^ 2 *
          v757872 v w042989 b (1 + (v333374 (v757872 v w042989 ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, w121947 w042989 w802511 b _ w315501]
    have h := w741706 X w683356 i w Φ' (v757872 v w042989 b) V V' (hV.le.trans w528567) (w036682 b) _ (w233430 _ w315501) e0 w469303
      (w445233 _ w315501).1 (w445233 _ w315501).2 w722886
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact w528567
  have w132172 : v485645 w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [w683356.1]; exact hx1
  have hch := w673005 (v757872 v w042989) (fun z => v485645 w (𝒮.𝔸.val i (X.ι z))) (fun z => (v485645 w).nonneg _) he
    w132172 w424931 m le_rfl a
  rw [w165578, w284340, ← w683356.1]
  change v485645 w (𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (v485645 w).nonneg (𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x)))
  have h1 : v485645 w (𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc v485645 w (𝒮.𝔸.val i (X.ι (v333374 (v757872 v w042989 ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end w439130.V.w564828.w772755.w071360
