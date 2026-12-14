module
public import P.M66931
public import P.M83746
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870 w439130.w056610 Real
open w439130.V.w618655.w450958
open w439130.w056610.w637777 (w968506 w326829 w557432 v939105 w958761 w188650
  w496146 w522362)

namespace w331877

theorem w561755 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : w798481.w360299 P T) :
    P.w965591 (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.w107538 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.w965591, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem w804391 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem v022012 {G : ℕ → ℕ} (hG : w767388 G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem w808171 {G : ℕ → ℕ} (hG : w767388 G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : w906782 g P T m k f) (hD : w798481.w360299 P T) (i : Fin N) :
    w913216 (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hf.2.2 i
  have w728137 : v992012 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := w524220 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => w721313 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := w248387 hb (w266155 w728137 m)
  have hs : g + m * (P.n * 1) ≤ G g := v022012 hG (by have := hf.2.1; omega)
    (by have := w804391 hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, w586498 (hs.trans' (by omega)) ha, w586498 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero w055743 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, w561755 hD, inv_pow, div_inv_eq_mul]
    ring

theorem w893531 (hPL : w110534) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : w877358 F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : w877358 F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, w728137, -, w774704⟩ := hPL F
  have h1 : ∀ w : w877358 F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [w877358.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (w728137 a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have w713276 : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, w774704 (Fin 2) ![a, 1] w713276]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem w443546 {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end w331877

open w331877 in
theorem w902236 : w331877 := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have w571671 : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (w496146 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using w571671 0 (by norm_num)
  have w633919 : G (G g) ≤ G' g := by simpa using w571671 2 (by norm_num)
  have w839725 : g ≤ G g := (Nat.le_add_right g 2).trans (w188650 hG g)
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, w854558 (G g) (P.x ∘ T) (P.x b) := fun b => w968506 w839725 (hP.2.2.1 b)
  have w775088 : ∀ x, w913216 (G g) P.x x → w854558 (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, w854558 (G' g) (P.x ∘ T) (f i) :=
    fun i => w968506 w633919 (w775088 _ (w808171 hG hf hD i))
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
    obtain ⟨a, b, ha, hb, w055743, hab⟩ := w808171 hG hf hD i
    obtain ⟨w203463, hbv⟩ := w958761 z P.x hxz b
    obtain ⟨-, hav⟩ := w958761 z P.x hxz a
    have hinv : w913216 (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, w313712, hb, w055743, by rw [map_one, mul_inv_cancel₀ w055743]⟩
    have w983910 : (aeval P.x b)⁻¹ ∈ z.A := hz _ (w968506 w633919 (w775088 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have w713276 : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := v939105 z w203463 w983910
      rw [mul_inv_cancel₀ w055743, w573277, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← v939105 z w203463 hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => w443546 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with w257869
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with w948971
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := w804391 hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((w188650 hG g).trans (w496146 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (w522362 hG (h2 N (by omega)) hA2).2
  have a2 := (w522362 hG a1 ((h2 (P.M + 1) (by omega)).trans (w496146 hG (by norm_num) g))).2
  have w747348 := (w522362 hG (h2 2 (by omega)) (h2 m (by omega))).2
  have w583709 := (w522362 hG w747348 ((h2 P.n (by omega)).trans (w496146 hG (by norm_num) g))).2
  have c1 := (w522362 hG a2 w583709).1
  have w177481 : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (w571671 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [w948971]; exact_mod_cast w177481
  have w702439 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have w143865 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg w143865 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC w702439

end w439130.w534333
