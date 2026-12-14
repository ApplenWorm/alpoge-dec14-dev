module
public import P.M15158

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : v294081 K F)

private theorem w710203 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem w590253 : z.val 1 = 1 := by rw [w710203 z (one_mem _)]; exact map_one z.φ

private theorem w390056 : z.val 0 = 0 := by rw [w710203 z (zero_mem _)]; exact map_zero z.φ

private theorem w276910 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [w710203 z ha, w710203 z hc, w710203 z (mul_mem ha hc), ← map_mul]; rfl

private theorem w188545 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← w276910 z ha ha', mul_inv_cancel₀ h0, w590253]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem w510277 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let w714578 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval w714578 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval w714578 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval w714578 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ w714578) = fun i => z.val (ξ i) := funext fun i => (w710203 z (hξ i)).symm
  rw [w710203 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem w544671 (hG : w767388 G) (hz : w845992 (G g₁) y z) {c : K} (hc : w854558 g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, w573381⟩

theorem w215260 (hG : w767388 G) (hz : w845992 (G g₁) y z) {a c : K}
    (ha : w854558 g₁ y a) (hc : w854558 g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  w276910 z (w544671 z hG hz ha) (w544671 z hG hz hc)

theorem w121472 (hG : w767388 G) (hz : w845992 (G g₁) y z) {c : K}
    (hc : w854558 g₁ y c) (hci : w854558 g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  w188545 z (w544671 z hG hz hc) (w544671 z hG hz hci) h0

end Value

section w262670
variable {F : Type} [Field F] [NumberField F]

private theorem w897535 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem w116871 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem w754632 (w : FinitePlace F) (S : ℝ) : w542240 w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [w542240, h, ite_true]

omit [NumberField F] in
theorem w964232 (w : InfinitePlace F) (S : ℝ) : w542240 w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [w542240, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := w116871 w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem w971803 (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ w542240 w.1 S * X) : a ≤ R * X := by
  rw [w964232, w116871] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem w059355 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (w790653 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN w790653
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (w897535 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem w954499 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (w790653 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ w542240 w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [w754632, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (w059355 w hN w790653) ha).trans h

theorem w595473 (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (w790653 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (w897535 w N) (h ▸ w059355 w hN w790653)

end w262670

private theorem w542223 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem w997207 {G : ℕ → ℕ} (hG : w767388 G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (w240261 : v686540 P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : v294081 P.K F) (hz : w845992 (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ w874488.w621167 P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, w854558 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    w544671 z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [w874488.w621167, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, w590253, map_one] at h0
  have w793801 : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (w188545 z (hmem (w240261.coord b).1) (hmem (w240261.coord b).2) (P.x_ne b)).1
  have w502249 : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, w276910 z (hmem (w240261.coord i).1) (hmem (w240261.coord b).2), hinv, mul_comm]
  have w107972 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [w510277 z _ (fun i => hmem (w240261.ratio i b)) (P.g j)]
    simp only [w502249]
    exact w542223 (P.homogeneous j) _ y
  have w313712 : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [w107972, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have w713276 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, w390056, map_zero] at w313712
    norm_num at w313712
  refine ⟨j, w713276, ?_⟩
  rw [(w121472 z hG hz (w240261.form j b).1 (w240261.form j b).2 w713276).1, map_inv₀]
  exact inv_le_one_of_one_le₀ w313712

end w439130.w056610.w142954
