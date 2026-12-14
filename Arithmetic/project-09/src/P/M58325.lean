module
public import P.M32997
public import P.M00417
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.V.w214750.v879065.w830295
open w351061 MvPolynomial Matrix w439130.V.w618655 w439130.V.w564828 w439130.V.w564828.v879065 w439130.V.w564828.v879065.w456054
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : v294081 K ℚ)

theorem w557432 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [v294081.val, hx]

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (add_mem hx hy), ← map_add]
  rfl

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (mul_mem hx hy), ← map_mul]
  rfl

theorem v701206 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (sub_mem hx hy), ← map_sub]
  rfl

theorem v245946 (k : ℤ) : z.val (k : K) = k := by
  rw [w557432 z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem v767216 : z.val (0 : K) = 0 := by simpa using v245946 z 0

theorem v511997 : z.val (1 : K) = 1 := by simpa using v245946 z 1

theorem v122144 (hl : v547350 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (v767216 z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← v939105 z hx hi, mul_inv_cancel₀ hx0, v511997]

theorem v834441 (hl : v547350 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, w573381⟩ := v122144 z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← w573381]
  exact ⟨mul_mem hx hi, v939105 z hx hi⟩

theorem v722519 (hl : v547350 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have w462571 : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using v511997 z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, v939105 z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using w462571 n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(w462571 n).2]; exact pow_ne_zero n h
    obtain ⟨hi, w573381⟩ := v122144 z hl (w462571 n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (w462571 n).2]
    exact ⟨hi, w573381⟩

end Values

section w991617
variable {G : ℕ → ℕ}

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem w666759 {X : w289150} {g g' : ℕ} (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

def w328027 (X : w289150) (h : AlgebraicIndependent ℚ X.y) : w198150 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem w809751 (sz : v074912.v602443 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) {x : X.K} (hx : w854558 g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : w854558 (G g) X.y (m : X.K) :=
  (sz.1 (w328027 X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem w501722 (sz : v074912.v602443 G) (hG : w767388 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) {a b : X.K}
    (ha : w854558 g X.y a) (hb : w854558 g X.y b) : w854558 (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (w328027 X hX.indep) g b b hb hb).2.2.2.1
  have ha' := w968506 ha (hG.v269580 g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (w328027 X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem w462385 (sz : v074912.v602443 G) (hG : w767388 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) {a : X.K}
    (ha : w854558 g X.y a) : w854558 (G (G g)) X.y (1 + a) := by
  have h1 := w809751 sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := w968506 ha (hG.v269580 g).le
  have h := (sz.1 (w328027 X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem w081309 (sz : v074912.v602443 G) (hG : w767388 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) (a : Fin X.s) {x : X.K}
    (hx : w854558 g X.y x) : w854558 (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have w839725 := (hG.v269580 g).le
  refine (sz.2.2.2.2.2.2.2.1 (w328027 X hX.indep) (G g) (X.D a) x ⟨hcard.trans w839725, hcard.trans w839725, fun i => ?_⟩
    (w968506 hx w839725))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [w289150.y] using X.vertical a _ hc
    show w854558 (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact w809751 sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [w289150.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show w854558 (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact w809751 sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem w865084 (sz : v074912.v602443 G) (hG : w767388 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) (a : Fin X.s) {x : X.K}
    (hx : w854558 g X.y x) : w854558 (G^[4] g) X.y (X.D a x / x) :=
  w501722 sz hG (w666759 hX ((hG.v269580 g).le.trans (hG.v269580 (G g)).le)) (w081309 sz hG hX a hx)
    (w968506 hx ((hG.v269580 g).le.trans (hG.v269580 (G g)).le))

theorem w522420 {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    v992012 g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem w253998 (sz : v074912.v602443 G) {X : w289150} {g : ℕ} (hX : X.v074912 g) {f y : X.K} (hf : w854558 g X.y f)
    (hy : w854558 g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : w854558 (G g) X.y (f / y ^ k) := by
  have hq : w913216 g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine w522420 _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine w522420 _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (w328027 X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end w991617

section w775258

def v485645 {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem w008309 {s s' : ℕ} (e : Fin s ↪ Fin s') : (v485645 e)ᵀ * v485645 e = 1 := by
  ext a c
  simp [v485645, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem w806886 (ext : w850248.w469660) {X X' : w289150} (ε : X.v938478 X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = v485645 ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := w423420 ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [w289150.row, mulVec, dotProduct, v485645, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, v767216]

theorem w520211 {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (w681963 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (v485645 ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := w693691 (e' * v485645 ι) ((v485645 ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 w681963), w008309])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end w775258

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem w027455 (hA : w199544 G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.w324033 hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem w988879 (hA : w199544 G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.w324033 (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.w397981 g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.v269580 g).trans_le (hH.w324033 (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.w877084 i g)
  have a1 := hH.v904578 h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.v904578 a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.v904578 a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.v707039 (hH.v707039 a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem v708517 (hG : w767388 G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.w877084 i b)
  have a1 := hG.v707039 (i := 0) hR hR
  have a2 := hG.v707039 a1 (one 1 le_rfl)
  have a3 := hG.v904578 (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.v707039 (one 3 (by norm_num)) a3

end Bounds

end w439130.V.w214750.v879065.w830295

namespace w439130.V.w214750.v879065
open w351061 Matrix w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v879065
open w439130.V.w564828.v879065.w456054 w830295

theorem w858748 : w648150 := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : w767388 G := hA.1.1
  have hH : w767388 H := hA.2.2.1
  have w513829 : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have w162600 : X.w262278 G (G g) J := mono G G' X g (G g) 1 J hG (hG.v269580 g).le le_rfl
        (fun b _ => w027455 hA (by norm_num) b) hD
  have w284504 : X.w262278 G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.w016201 4 g) le_rfl (fun b _ => w027455 hA (by norm_num) b) hD
  have w889387 := (values X (G g) J).1 w162600
  have w107972 := (values X g J).2 ⟨hD.1, hD.2.1, w889387.2.2.1, w889387.2.2.2⟩
  have w611673 : ∀ x, w854558 (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 w284504).2.2.2
  have w240261 : ∀ f ∈ Φ, w854558 g X.y f := hΦ.2
  have w956671 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => w611673 f (w968506 (w240261 f hf) (hG.w016201 4 g))
  have w164897 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => w611673 _ (w865084 sz hG hD.1 a (w240261 f hf))
  have w713276 : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (w107972 f (w240261 f f.2)).1 (h0 f f.2)
  have w774704 : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (w107972 f (w240261 f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) w513829)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := w212057 (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨w225177, w825048, w926297⟩ := hB w713276
  have w347809 : 2 * (g + 1) * v296260 B ≤ J := by
    have hm0 : 0 ≤ v296260 B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * v296260 B ≤ 2 * (g * G g * J) := w825048.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * v296260 B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have w551013 := w988879 hA g
  have w311048 : X.w262278 H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.w016201 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [w644862 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 w513829]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, w178258, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) w311048
  have w560094 : g ≤ g₂ := (hH.w016201 7 g).trans w178258
  have hX' : X'.v074912 g₂ := hD'.1
  have w097670 : w854558 g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, v767216] at hyv; exact hu0 hyv.symm
  have w214366 : ∀ f ∈ Φ, w854558 g₂ X'.y (ε.j f) := fun f hf => w968506 (ε.size g f (w240261 f hf)) w560094
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have w614938 : w133511 (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have w810971 := v708517 hG (hΦ.1.trans w560094) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.w324033 (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact w968506 (w462385 sz hG hX' w097670) (hG.w324033 (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact w968506 (w253998 sz hX' (w214366 f f.2) w097670 hy0 k (by omega))
          (hG.w324033 (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.w397981 g₂).trans (hG.w324033 (by norm_num) le_rfl))
    have a1 := hG.v904578 h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.v707039 a1 (le_trans (by norm_num) (hG.w877084 8 g₂))
  have w431364 : X'.w262278 G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.w016201 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.w324033 (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', w378092, hsub⟩ := level X' (G^[6] g₂) S (w666759 hX' (hG.w016201 6 g₂)) w614938
  obtain ⟨e', w681963, w968821⟩ := free X' (E ∪ B) Φ' _ J trivial w431364 w378092
  have hA' : ∀ x, w854558 (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 w431364).2.2.2
  have hle : ∀ x, w854558 (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (w968506 hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (w968506 w097670 (hG.w016201 6 g₂))
  have w257781 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (w956671 f hf)
  have w576147 : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have w936119 : X'.z.val (1 + y) = 1 + u := by rw [v854966 _ (one_mem _) hyA, v511997, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, v767216] at w936119
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne w936119
  have hq := v834441 _ X'.isLocal w576147 hyA (by rw [hyv]; exact hu0)
  rw [w936119, hyv] at hq
  have w826553 : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (w865084 sz hG (w666759 hX' ((hG.v269580 g₂).le.trans (hG.v269580 (G g₂)).le)) b (w462385 sz hG hX' w097670))
  have w324273 : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (w968506 (w865084 sz hG hX' b (w214366 f hf)) (hG.w324033 (by norm_num) le_rfl))
  have w157548 : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨w840784, w710571⟩ := v722519 _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(v834441 _ X'.isLocal (w257781 f hf).1 w840784 (by rw [w710571, hyv]; exact zpow_ne_zero _ hu0)).2, w710571, hyv, (w257781 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have w542003 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (w826553 b)
    simp only [w289150.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [w237267 _ w542003 hy0, w896831 _ hy0 hy1, v701206 _ (w324273 f hf b)
      (mul_mem (intCast_mem _ k) hm), v939105 _ (intCast_mem _ k) hm, v245946, v939105 _ hq.1 (w826553 b), hq.2]
    ring
  obtain ⟨e, σ, he, w220781⟩ := w520211 ε.e e' w681963
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [w806886 ext ε f (w164897 f hf)]
    exact w220781 _ a
  have w839087 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : v296260 (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ v296260 E + J / (g + 1) := by
    have w374189 : v296260 (E ∪ B) ≤ v296260 E + v296260 B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have w918091 : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [v296260]
      linarith
    have w403719 : g ≤ G^[6] g₂ := w560094.trans (hG.w016201 6 g₂)
    have w305946 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast w403719
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left w513829 (by positivity) (by push_cast; linarith)
    have hb : v296260 B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, w948611 (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) w926297⟩
  · rw [hm f f.2 a]
    have h := w968821 none (ε.j f) (w839087 f f.2) (fun q h => by cases h) (σ a)
    simp only [w440787, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := w968821 (some q) (ε.j f) (w839087 f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [w440787, bound, Option.elim] at h
    exact_mod_cast h
  · have w678527 : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, w678527⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := w968821 (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [w440787, Option.elim]
      rw [w157548 f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [w440787, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := w968821 (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [w440787, Option.elim]
      rw [w936119, hq, Rat.cast_one]) (σ a)
    simp only [w440787, bound, Option.elim] at h
    exact_mod_cast h

end w439130.V.w214750.v879065
