module
public import P.M73945
public import P.M76740
public import P.M16915

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open w813411

private theorem w800698 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (w362772 j₀ t).a₁ = 0 ∧ (w362772 j₀ t).a₂ = 0 ∧ (w362772 j₀ t).a₃ = 0 := by
  unfold w362772
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem w429252 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem w305087 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def w708483 {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem w848815 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (w708483 a b x e p) = w708483 (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [w708483, map_sum, map_prod, map_ofNat]

private theorem w116990 {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    w213862 W p T = w708483 W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have w207071 : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have w788767 : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, w207071]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [w526547, hb₂, w207071, w788767]; ring
  rw [w213862, w546650, hs, hq, w305087 h₁ h₂ h₃, w708483, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def w219647 {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def w143775 {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem w108968 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (w219647 a b x₁ x₂) = w219647 (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [w219647, map_ofNat]

private theorem w768985 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (w143775 a b u v w z) = w143775 (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [w143775, map_ofNat]

private theorem w093924 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ w143775 W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, w143775]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem w655244 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      w219647 W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have w713276 : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have w869344 : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 w869344).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne w713276]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h w713276]
  simp only [Matrix.cons_val_zero, w219647]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem w229706 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem w267881 {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have w967363 : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (w229706 w967363 hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem w532505 {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : w219647 W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), w143775 W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (w713276 : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with w677583
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have w268958 : S.xRep 0 = x 1 := by simp [w677583]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [w268958]⟩, ?_⟩
      obtain ⟨w109726, w317364⟩ := w655244 h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨w109726, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [w219647] at hd w317364
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination w317364 - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨w532320, hkx⟩, ⟨w409520, w510297⟩⟩ := ih (by omega)
      refine ⟨⟨w409520, w510297⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have w288221 : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [w510297, w268958]; exact w713276 _ hmem
      obtain ⟨w022392, hsum⟩ := w093924 h₁ h₂ h₃ w409520 hS0 w288221
      have w081924 : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [w081924, hsub, w510297, w268958, hkx] at hsum
      rw [w081924] at w022392
      refine ⟨w022392, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [w143775] at hsum h'
      have w469865 : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (w713276 _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right w469865
  have w264725 : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases w053627 : k + 1 ≤ p - 1
    · exact (key k hk w053627).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (w264725 k hk hkp).2⟩
  obtain ⟨w308160, w246520⟩ := w264725 (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    w229706 w308160 hS0 (by rw [w246520, hlast, w268958])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (w264725 (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def w098335 (j₀ : ℤ) : w854936 :=
  if j₀ = 1728 then -27 else -27 * w094837

private noncomputable def w393556 (j₀ : ℤ) : w854936 :=
  if j₀ = 1728 then -54 * w094837 else -54

private theorem w207924 (t : ℂ) : w396698 t w094837 = t := rfl

private theorem w644166 (j₀ : ℤ) (t : ℂ) :
    w396698 t (w098335 j₀) = (w362772 j₀ t).a₄ := by
  unfold w098335 w362772
  split_ifs <;> simp [w207924, map_ofNat]

private theorem w262694 (j₀ : ℤ) (t : ℂ) :
    w396698 t (w393556 j₀) = (w362772 j₀ t).a₆ := by
  unfold w393556 w362772
  split_ifs <;> simp [w207924, map_ofNat]

private theorem w637395 (j₀ : ℤ) :
    w357211 (w098335 j₀) = (w529820 ℂ j₀).a₄ := by
  unfold w098335 w529820 w362772
  split_ifs <;> simp [w709147, map_ofNat]

private theorem w373153 (j₀ : ℤ) :
    w357211 (w393556 j₀) = (w529820 ℂ j₀).a₆ := by
  unfold w393556 w529820 w362772
  split_ifs <;> simp [w709147, map_ofNat]

private noncomputable def w258955 (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : w854936 :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem w754755 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    w396698 t (w258955 f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem w385727 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    w357211 (w258955 f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (w186983 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (w186983 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem w722263 {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    w708483 a b x e p = w708483 a b x' e p := by
  unfold w708483
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem w356465 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem w376089 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    w219647 W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (w655244 h₁ h₂ h₃ h2 h (w356465 h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem w473676 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := w356465 h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem w439155 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    w143775 W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have w967363 : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (w093924 h₁ h₂ h₃ w967363 hP0 (w267881 hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem w312320 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem w941776 : w613939 := by
  intro j₀ p T f w095346 hp w729210 hT hf
  have w741467 : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := w258955 f p w741467 with w836095
  set A := w098335 j₀ with w948971
  set B := w393556 j₀ with w332491
  set D : w854936 := -16 * (4 * A ^ 3 + 27 * B ^ 2) with w134855
  have hsL := w800698 j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ w800698 j₀ t
  have w552858 : ∀ t, w396698 t A = (w362772 j₀ t).a₄ := w644166 j₀
  have hBt : ∀ t, w396698 t B = (w362772 j₀ t).a₆ := w262694 j₀
  have w378312 : ∀ t, w396698 t D = (w362772 j₀ t).Δ := by
    intro t
    rw [w429252 (hs t).1 (hs t).2.1 (hs t).2.2, ← w552858, ← hBt]
    simp [w134855, map_ofNat]
  have hD0 : w396698 0 D ≠ 0 := by
    rw [w378312, w429252 (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases w095346 with h | h <;> simp [h, w362772]
  set E := w606183 D hD0 with w730890
  have w430777 : ∀ k, 0 < k → k < p → w357211 (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [w836095, w385727 w741467 h1 h2, (hf k h1 h2).2]
  have w178899 : ∀ k, 0 < k → k < p → ∀ t, w396698 t (X k) = f k t := fun k h1 h2 t ↦
    w754755 w741467 h1 h2 t
  have w748681 : w357211 A = (w529820 ℂ j₀).a₄ := w637395 j₀
  have w482950 : w357211 B = (w529820 ℂ j₀).a₆ := w373153 j₀
  have hDL : w357211 D = (w529820 ℂ j₀).Δ := by
    rw [w429252 hsL.1 hsL.2.1 hsL.2.2]
    simp [w134855, w748681, w482950, map_ofNat]
  have w974015 : w357211 E = (w529820 ℂ j₀).Δ⁻¹ := by rw [w730890, w478698, hDL]
  have hp1 : 0 < 1 := one_pos
  have w832169 : 1 < p := by omega
  have w952356 : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (w186983 (f 1)) := by
    have := (hf 1 hp1 w832169).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, w168826⟩ := w347656 ℂ j₀ p T (w186983 (f 1)) hp w729210 hT w952356
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := w168826 k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, w382761]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have w382075 : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t (w219647 A B (X 1) (X 2)) = 0 := by
    refine w055220 ?_
    rw [w108968, w748681, w482950, w430777 1 hp1 w832169, w430777 2 two_pos (by omega), one_nsmul]
    exact w376089 hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      w396698 t (w143775 A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ w055220 ?_
    obtain ⟨w578897, w053627⟩ := Finset.mem_Icc.1 hk
    rw [w768985, w748681, w482950, w430777 k (by omega) (by omega), w430777 1 hp1 w832169,
      w430777 (k + 1) (by omega) (by omega), w430777 (k - 1) (by omega) (by omega), one_nsmul]
    exact w439155 hsL.1 hsL.2.1 hsL.2.2 hT w578897 (by omega)
  have w726199 : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t (X (p - 1) - X 1) = 0 := by
    refine w055220 ?_
    rw [map_sub, w430777 (p - 1) (by omega) (by omega), w430777 1 hp1 w832169, one_nsmul,
      w312320 hT (by omega), sub_self]
  have w752278 : ∀ g : w854936, w396698 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t g ≠ 0 :=
    fun g hg ↦ (w376676 g).continuousAt.eventually_ne hg
  have w079771 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), w396698 t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ w752278 _ ?_
    obtain ⟨w578897, w053627⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, w178899 k (by omega) (by omega), w178899 1 hp1 w832169, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 w832169, one_nsmul, sub_ne_zero]
    exact w267881 hT₀ w578897 (by omega)
  have w344235 : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine w752278 _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, w178899 1 hp1 w832169, w552858, hBt, ← hx0 1 hp1 w832169, one_nsmul]
    exact w473676 hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have w536993 : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t D ≠ 0 := w752278 D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (w362772 j₀ t).a₄ * f 1 t + (w362772 j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (w362772 j₀ t).a₄ * f 1 t + (w362772 j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (w362772 j₀ t).a₄ * f 1 t + (w362772 j₀ t).a₆))
  let S : (t : ℂ) → (w362772 j₀ t).toAffine.Point := fun t ↦
    if h : (w362772 j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : w854936 := (-48 * A) ^ 3 * E with w094489
  have w513829 : (fun t : ℂ ↦ w420111 (w362772 j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = w396698 t J
    rw [w420111, w305087 (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, w094489, map_mul, map_pow,
      map_mul, w730890, w233354, w378312, w552858]
    simp [map_ofNat]
  refine ⟨(w708483 A B X E p : w854936), S, w376676 _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show w357211 _ = _
    rw [w848815, w748681, w482950, w974015, w116990 hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine w722263 _ _ _ fun k hk ↦ ?_
    obtain ⟨w578897, w053627⟩ := Finset.mem_Ico.1 hk
    exact w430777 k (by omega) w053627
  · rw [w513829]
    exact w376676 J
  · rw [w513829]
    show w357211 J = _
    rw [w094489, map_mul, map_pow, map_mul, w974015, w748681, w420111, w305087 hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds w536993, self_mem_nhdsWithin] with t hΔ ht
    rw [w378312] at hΔ
    have w846707 : t ≠ 0 := ht
    intro h
    rw [w420111, div_eq_iff hΔ, w305087 (hs t).1 (hs t).2.1 (hs t).2.2,
      w429252 (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases w095346 with hj | hj <;> simp [hj, w362772] at h
    · exact w846707 h
    · exact w846707 (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [w382075, hsG, w726199, w079771, w344235, w536993] with t h1 h2 h3 h4 h5 w911673
    rw [w108968, w552858, hBt, w178899 1 hp1 w832169, w178899 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), w143775 (w362772 j₀ t).a₄ (w362772 j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨w578897, w053627⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [w768985, w552858, hBt, w178899 k (by omega) (by omega), w178899 1 hp1 w832169,
        w178899 (k + 1) (by omega) (by omega), w178899 (k - 1) (by omega) (by omega)] at this
    rw [map_sub, w178899 (p - 1) (by omega) (by omega), w178899 1 hp1 w832169, sub_eq_zero] at h3
    have w110434 : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨w578897, w053627⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, w178899 k (by omega) (by omega), w178899 1 hp1 w832169, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, w178899 1 hp1 w832169, w552858, hBt] at h5
    rw [w378312] at w911673
    have w500833 : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (w362772 j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((w362772 j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero w911673).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨w472461, hmul⟩ := w532505 (hs t).1 (hs t).2.1 (hs t).2.2 hp w729210
      (fun k ↦ f k t) hns w500833 h1 h2' w110434 h3
    rw [hSt]
    refine ⟨w472461, ?_, hmul⟩
    show w396698 t (w708483 A B X E p) = _
    rw [w848815, w116990 (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), w730890,
      w233354, w378312, w552858, hBt]
    refine w722263 _ _ _ fun k hk ↦ ?_
    obtain ⟨w578897, w053627⟩ := Finset.mem_Ico.1 hk
    rw [w178899 k (by omega) w053627, hmul k (by omega) w053627]

end w387988
