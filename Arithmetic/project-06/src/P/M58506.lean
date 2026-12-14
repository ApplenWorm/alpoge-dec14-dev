module
public import P.M89751
public import P.M21377

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870 w439130.w056610 Real
open w439130.V.w618655.w450958
open w439130.w056610.w637777 (w968506 w557432 v939105 w958761)
open w439130.w534333.w331877 (w561755 w893531 w443546)

namespace w331877

theorem v022012 {a : ℕ} {G : ℕ → ℕ} (hG : w733139 a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.w609506 g))

theorem w808171 {a : ℕ} {G : ℕ → ℕ} (hG : w733139 a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : w790775 a P T) (hf : w906782 g P T m k f)
    (hD : w798481.w360299 P T) (i : Fin r) : w913216 (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, w190203, hpq⟩ := hf.2.2 i
  have w728137 : v992012 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := w524220 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => w721313 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := w248387 hq (w266155 w728137 m)
  have hs : g + m * (P.n * 1) ≤ G g := v022012 hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, w586498 (hs.trans' (by omega)) hp, w586498 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero w190203 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, w561755 hD, inv_pow, div_inv_eq_mul]
    ring

theorem w230112 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.w496146 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have h1 : 2 ≤ G^[1] g := by have := hG.v707039 g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.w522362 (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have w317265 : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.w522362 (up w317265 le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have w747348 : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.w522362 (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have w887293 : 2 * m ≤ G^[2] g := by omega
  have w583709 : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.w522362 (up w887293 (by norm_num)) (by omega)
  have w493100 : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.w522362 (up a2' le_rfl) (up w493100 le_rfl)
  have w306810 : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact w306810.trans (hS.le (by norm_num) le_rfl)

end w331877

open w331877 in
theorem w902236 : w777336.w331877 := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have w571671 : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using w571671 0 (by norm_num)
  have w633919 : G (G g) ≤ G' g := w571671 2 (by norm_num)
  have w839725 : g ≤ G g := by simpa using hG.w016201 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, w854558 (G g) (P.x ∘ T) (P.x b) := fun b => w968506 w839725 (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have w775088 : ∀ x, w913216 (G g) P.x x → w854558 (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, w854558 (G' g) (P.x ∘ T) (f i) :=
    fun i => w968506 w633919 (w775088 _ (w808171 hG hT hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (w968506 hg' (hP.2.2.1 b))
  have w573277 : z.val 1 = 1 := by rw [w557432 z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, w573277]
  have w313712 : v992012 (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := w191211 (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, w913216 (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨p, q, hp, hq, w190203, hpq⟩ := w808171 hG hT hf hD i
    obtain ⟨w004919, hqv⟩ := w958761 z P.x hxz q
    obtain ⟨-, w710571⟩ := w958761 z P.x hxz p
    have hinv : w913216 (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, w313712, hq, w190203, by rw [map_one, mul_inv_cancel₀ w190203]⟩
    have w983910 : (aeval P.x q)⁻¹ ∈ z.A := hz _ (w968506 w633919 (w775088 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have w713276 : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := v939105 z w004919 w983910
      rw [mul_inv_cancel₀ w190203, w573277, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← w710571, ← v939105 z w004919 hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => w443546 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with w257869
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with w948971
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← w257869, ← w948971] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have w620509 := fun i => w893531 hPL (z.val (f i))
  have w328808 := fun l => w893531 hPL (z.val (P.x (T l)))
  let S : Set (w877358 F) := (⋃ i, Function.support fun w : w877358 F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : w877358 F => log⁺ (w.norm (z.val (P.x (T l))))
  have w704948 : S.Finite := (Set.finite_iUnion fun i => (w620509 i).1).union (Set.finite_iUnion fun l => (w328808 l).1)
  have w234599 : Function.support c ⊆ S := by
    intro w hw
    by_contra w945463
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at w945463
    rw [hc w]
    simp [w945463.1, w945463.2]
  refine ⟨w704948.subset w234599, ?_⟩
  have w430589 : ∀ i, (Function.support fun w : w877358 F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑w704948.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have w268958 : ∀ l, (Function.support fun w : w877358 F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑w704948.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have w338353 : Function.support c ⊆ ↑w704948.toFinset := by rw [Set.Finite.coe_toFinset]; exact w234599
  have s1 : ∑ w ∈ w704948.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (w620509 i).2, finsum_eq_sum_of_support_subset _ (w430589 i)]
  have s2 : ∑ w ∈ w704948.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (w328808 l).2, finsum_eq_sum_of_support_subset _ (w268958 l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c w338353, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have w177481 : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := w230112 hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [w948971]; exact_mod_cast w177481
  have w702439 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have w143865 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg w143865 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC w702439

end w439130.w777336
