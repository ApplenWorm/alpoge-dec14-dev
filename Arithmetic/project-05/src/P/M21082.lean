module
public import P.M28577
public import P.M19023

@[expose] public section

noncomputable section
namespace w439130.w329409
open MvPolynomial w439130.V.w618655 w439130.V.w214750.v518328

private theorem w331226 {G : ℕ → ℕ} (h : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem w220548 {G : ℕ → ℕ} (h : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (w331226 h b).le hij

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w756892 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem w924115 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem v948391 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem v019585 {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem v111160 (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem v729391 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem v956128 {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem w422314 : w283610 := by
  classical
  intro G G' hL w727006 w810432 factor E _ O g γ ι _ c ξ R hQ w887369 w592256 hR
  obtain ⟨w496484, -⟩ := w727006
  have w926297 := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (w220548 w926297 hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, w854558 k E.y a → w854558 k E.y b →
      w854558 (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (w496484 E (G k) a (-b) (w968506 (w331226 w926297 k).le ha)
      (w496484 E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | w854558 (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have w351976 : B.Finite :=
    (w810432 E (G g) (w887369.1.trans (w331226 w926297 g).le)).1.subset fun b hb => hb.1
  have w274833 : (0 : E.K) ∈ B :=
    ⟨w568469 _ (Nat.one_le_of_lt (w331226 w926297 g)), isAlgebraic_zero⟩
  obtain ⟨α, w962674, w013706⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) w351976 ⟨0, w274833⟩
  have w713276 : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    w592256 (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := w713276 α w962674.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with w350856
  have w831384 : ∀ b, r b ∈ O := fun b => by
    simp only [w350856]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have w055743 := w713276 b hb.2
    simp only [w350856]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero w055743 hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (w013706 b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have w573381 := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at w573381; exact zero_ne_one w573381, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, w573381, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ w854558 g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have w704948 : S.Finite :=
    (((w810432 E g w887369.1).1.subset fun s hs => hs.2.1).union (w351976.image _)).union (w351976.image _)
  have w799368 : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact w831384 b
    · exact (hunit b hb).2.1
  obtain ⟨w718016, w298347, -, w542852⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, w962674.2,
    w968506 (hG 3 (by norm_num))
      (hsub (w968506 (w331226 w926297 g).le (w887369.2.2 none)) w962674.1),
    w718016.sup (Subalgebra.fg_def.2 ⟨S, w704948, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => w298347 x hx) (Algebra.adjoin_le w799368)
    exact fun x hx => hle hx
  · exact fun s hs w240261 w290170 => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, w240261, w290170⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨w555943, hqz⟩ := hD none
  obtain ⟨w798102, w726387⟩ := w542852 D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have w153896 : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    w924115 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have w495851 : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact w153896 w555943
  have w808467 : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    w756892 hle (w726387 (b - α) (hb.2.isIntegral.sub w962674.2.isIntegral).isAlgebraic
      (w968506 (hG 3 (by norm_num)) (hsub hb.1 w962674.1)))
  have w378662 : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [w350856]
      split_ifs with h
      · exact Or.inl (v729391 D hz)
      · exact Or.inr (v729391 D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (w924115 hrR).mul ((w808467 b hb).sub w495851)
    · exact (w924115 hrR).mul (w495851.sub (w808467 b hb))
  have w205455 : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (w378662 b hb).neg.mul (w924115 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have w300491 : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, v948391 D hz hu0]
      exact w495851.add (w205455 b hb)
    · rw [hfac, v948391 D (neg_ne_zero.mpr hde) hu0, v111160]
      exact (w808467 b hb).add (w205455 b hb)
  have key : ∀ f ∈ gen c, w854558 g E.y f → IsIntegral R' (D f / f) := by
    intro f hf w596599
    by_cases w029106 : f = 0
    · rw [w029106, div_zero]
      exact isIntegral_zero
    obtain ⟨a, w452652, n, hfeq, w794032, w994966, w316962, hroots⟩ := factor E g γ c f w887369 hf w029106 w596599
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact w029106 (by rw [hfeq, zero_mul])
    have w728137 : ∀ s ⊆ w452652, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have w224255 : b ∈ B := ⟨w794032.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (w713276 b w224255.2)
        rw [Finset.prod_insert hbs, v948391 D hx0 hP0, v019585 D (w713276 b w224255.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (w300491 b w224255)) hP⟩
        simpa using w153896 (n b)
    obtain ⟨hP0, hP⟩ := w728137 w452652 subset_rfl
    rw [hfeq, v948391 D ha0 hP0]
    exact (w756892 hle (w726387 a w316962 (w968506 (hG 1 (by norm_num)) w994966))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (w336804 R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨w924115 (hle hs), w756892 hle (w798102 s hs)⟩
  refine ⟨w924115 (hSR s hs), ?_⟩
  rcases hs with (⟨w890153, w240261, w290170⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (w924115 (hSR s (Or.inl (Or.inl ⟨w890153, w240261, w290170⟩)))).mul (key s w890153 w240261)
  · exact w378662 b hb
  · rw [v956128 D (hunit b hb).1]
    exact (w924115 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (w205455 b hb)

end w439130.w329409
