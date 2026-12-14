import P.M21329
import P.M48751
import P.M12552

noncomputable section
namespace w439130.V.w121505.w575116
open NumberField Module Height MvPolynomial w439130.V.w618655 w439130.v875870 w667230
open w351061 (w719260)
open w439130.w966260.w930355 (v721114)

private theorem w010845 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 2 b P) : v992012 b P :=
  ⟨h.1, h.2⟩

private theorem w071623 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : v992012 g P) :
    v721114 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w211533 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w573381⟩

private theorem w950963 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, w854558 g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, w579418⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact w579418
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem w049252 {k : Type} [Field k] {V : w667230 k} {D : V.v211053}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.w660656 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem w632696 {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : w877358 F} {ℓ : ℝ} (hΦ : 𝒢.w746658 Φ N w ℓ) : 𝒢.w746658 Ψ N w ℓ := by
  obtain ⟨u, hu, w513829, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), w513829, hle⟩

def w667411 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s)
    (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : w439130.V.v294081 V.K F) (hloc : w439130.V.w214750.v547350 z)
    (w762077 : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑w107538
  dual i j := by
    rw [w197245 j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  w348245 := w762077
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def w707301 {ι : Type} (κ : ι → F) (φ : F) (c : w877358 F → ι) (T : Finset (w877358 F)) (h : T → F)
    (w : w877358 F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.w370835 else 0

private theorem w813755 (hPL : w110534) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : w877358 F → ι) (T : Finset (w877358 F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (w707301 κ φ c T h).support.Finite ∧ ∑ᶠ w, w707301 κ φ c T h w =
      (∑ᶠ w : w877358 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.w370835) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : w877358 F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : w877358 F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : w877358 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : w877358 F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.w370835 else 0 with hC
  have w167635 : ∀ w, w707301 κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [w707301, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [w707301, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have w428715 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have w004698 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (w428715 w (Finset.mem_coe.not.mp hT))
  have w213516 : (Function.support fun w => -A w).Finite :=
    w004698.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (w213516.union hBf).subset (Function.support_add _ _)
  have heq : w707301 κ φ c T h = fun w => -A w + B w - C w := funext w167635
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib w213516 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.w370835) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (w428715 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have w941848 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.w370835) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.w370835) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, w941848]
  ring

private theorem w785592 {w308426 w196953 H Y S B E d w900349 C1 w276988 g : ℝ} (hsum : w196953 = w308426) (w036682 : w196953 ≤ 1 / B * H + E + 2 * d * w900349)
    (hH : H ≤ S * (Y + d * C1)) (w152520 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * w900349 + C1 ≤ w276988) (w821773 : 0 ≤ C1) : w308426 ≤ 1 / (g + 1) * Y + (E + d * w276988) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have w299347 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd w821773]
  have h3 : d * (2 * w900349 + C1) ≤ d * w276988 := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith

structure w626514 (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  w667821 : w630835 1 (size (g + 1 + w353121 (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + w353121 (g + 1) 4)
  size_le : size (L + w353121 a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (w353121 g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + w353121 (g + 1) 4 + w353121 (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + w353121 (g + 1) 3) ≤ 2 ^ β
  w115411 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * w630835 N (size (L + w353121 a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (w630835 N (size (g + 1 + w353121 (g + 1) 5)) : ℕ)) ≤ C

theorem w535752 (hPL : w110534) (w634891 : w945519) (w333706 : w311652) (hLP : w345948) (w030833 : w686567)
    (hSR : w882758) (hCe : w242247) (w448648 : w413341) (hBC : w622459) (w386416 : w780227)
    (w252779 : w071911) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (w927910 : w637914 e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, w626514 g j (β g j) (Z g) (B g) a L N) :
    w662566 (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, w831488⟩ : ∃ L₁, L₁ = g + 1 + w353121 (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : w536890 (e g β₀ (finrank ℚ F) + Z₀) (P.v080867 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := w216371 (g + 1) 1
  have w903376 : 2 * w353121 (g + 1) 1 ≤ w353121 (g + 1) 2 := w415844 (g + 1) 1
  have w480103 : 2 * w353121 (g + 1) 2 ≤ w353121 (g + 1) 3 := w415844 (g + 1) 2
  have w769048 : 2 * w353121 (g + 1) 3 ≤ w353121 (g + 1) 4 := w415844 (g + 1) 3
  have hrank := hn.rank
  have w974734 := w915304 3 hrank
  have hL2 := hn.level
  have w849444 : g ≤ size (g + 1) := (Nat.le_succ g).trans (v986156 _)
  obtain ⟨w455764, w107538, w197245⟩ := w634891 k V 𝒜.τ 𝒜.independent
  have hτ := w950963 𝒜.independent w455764
  obtain ⟨z, w525928, w338755, w263014, w227493⟩ := hLP k V F P
  have w754258 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (w338755 _).2 (((𝒜.w817967 i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := w667411 𝒜 w107538 w197245 hτ z w263014 w227493 fun i => w754258 0 (𝒜.base i)
  have w107972 : z.val ∘ 𝒢.T = P.v080867 ∘ 𝒜.τ := by
    rw [w525928]
    rfl
  have w917343 : ¬ w536890 Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (w211533 (by omega) (w107972 ▸ h'))
  have w697889 : ¬ w536890 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (w211533 (by omega) (w107972 ▸ h'))
  have w262821 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + w353121 a' k' ≤ L₂ + w353121 a₂ 3 → 𝒢.w131981 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => w917343 ⟨H, hH,
      ⟨(w010845 hs).1.trans ((w666759 h3).trans hn.size_le), (w010845 hs).2.trans
        (Nat.pow_le_pow_right two_pos ((w666759 h3).trans hn.size_le))⟩, h0⟩⟩
  have w221876 : ∀ k', k' ≤ 4 → 𝒢.w131981 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    w262821 _ _ _ (by omega) le_rfl (by have := w220571 (g + 1) hk'; omega)
  have hR1 : 𝒢.w131981 (g + 1) 2 L₁ 3 := w262821 _ _ _ (by omega) (by omega) (by omega)
  have w043364 : 𝒢.w131981 a₂ 2 L₂ 3 :=
    w262821 _ _ _ (by omega) (by omega) (by omega)
  have w240261 : ∀ f, w854558 g 𝒜.τ f → v686540 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, w071623 w849444 hb, h0⟩
  have w721358 : ∀ i j, 𝒢.w799124 2 (g + 1) (𝒜.t i j) := fun i j => ⟨w754258 i j, w240261 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, w854558 g 𝒜.τ f → 𝒢.w799124 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (w221876 3 (by norm_num)) (w721358 0) 𝒜.w891976 f (w240261 f hf)
  have w724196 := fun L => (w333706 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have w157548 : ∀ x y : V.K, 𝒢.w799124 2 (g + 1) x → 𝒢.w799124 2 (g + 1) y → y ≠ 0 →
      𝒢.w799124 2 (g + 2 + w353121 (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨w713276, hyi⟩ := (w333706 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (w221876 0 (by norm_num)) hy
    have hx2 : 𝒢.w799124 2 (g + 2) x := 𝒢.w781718 (by norm_num) le_rfl (by omega) hx'
    have hmul := w919850 𝒢 (w724196 (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (v939105 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := v511997 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, w713276 hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := v939105 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have w839396 : ∀ x y : V.K, 𝒢.w799124 2 (g + 2 + w353121 (g + 1) 1) x → 𝒢.w799124 2 (g + 1) y →
      𝒢.w799124 2 (g + 2 + w353121 (g + 1) 1 + w353121 (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.w799124 2 (g + 2 + w353121 (g + 1) 1) y := 𝒢.w781718 (by norm_num) le_rfl (by omega) hy
    exact ⟨w919850 𝒢 (w724196 _) (by omega) (by omega) (by omega) le_rfl hx' hy2, v939105 z hx'.1 hy.1⟩
  have w313712 : ∀ i j, 𝒢.w799124 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := w439130.w966260.w930355.w633780
    have h1 := (w724196 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact w721358 i j)
      (w651659 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (w196851 le_rfl 1 (by norm_num)) (w102877 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.w781718 (by norm_num) le_rfl (by omega) h1
  have w954231 := w030833 k V q s 𝒜 w107538 w197245
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (w221876 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, w721358 i j⟩) w954231.1
  rw [hn.w667821] at hbc
  have hb1 : ∀ (w : w877358 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have w113067 : ∀ (w : w877358 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← w525928]
      exact hi j
    rw [w525928]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have w916475 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have w513270 := w252779 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (w221876 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => w721358 i j) (fun i => ⟨w049252 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 w916475
    (fun i O hO l => (w954231.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ w113067
  have w362383 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have w596599 : ∀ i f, w854558 g 𝒜.τ f → (w834560 (⇑w107538) (𝒜.t i) f).Finite ∧
      (w834560 (⇑w107538) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ w834560 (⇑w107538) (𝒜.t i) f, 𝒢.w799124 2 L₁ u := fun i f hf =>
    w831488 ▸ w448648 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (w221876 4 le_rfl) (by omega) (w721358 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (w834560 (⇑w107538) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ w362383.1.toFinset.biUnion (fs i)
  have w379000 : ∀ i f, w854558 g 𝒜.τ f → ∀ u ∈ w834560 (⇑w107538) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, w362383.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (w596599 i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have w887164 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have w632446 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have w942945 : ∀ u ∈ Φ, 𝒢.w799124 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.w781718 (by norm_num) le_rfl (by omega) (w721358 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact w313712 i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : w854558 g 𝒜.τ f := w362383.1.mem_toFinset.1 hf
      simp only [fs, (w596599 i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (w596599 i f hf').2.2 u hu
  have w026163 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have w998640 : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          w362383.1.toFinset.biUnion (fs i)).card ≤ s + s + size (w353121 g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : w854558 g 𝒜.τ f := w362383.1.mem_toFinset.1 hf
          simp only [fs, (w596599 i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (w596599 i f hf').1]
          exact (w596599 i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ w362383.1]
          exact Nat.mul_le_mul_right _ w362383.2
    refine (Finset.sum_le_card_nsmul _ _ _ w998640).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases w927910 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [w831488]; exact hn.frame) w026163 w942945 with hex | hgf
  · exact absurd hex w697889
  rw [← w525928]
  have w018247 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have w336326 : ∀ i, κ i ≠ 0 := fun i => w049252 ⟨P.pt, hP i⟩ (hκ i).1
  have w767044 : ∀ w : T, h w ≠ 0 := fun w => w049252 ⟨P.pt, hP _⟩ (hD w).2.1
  have w879684 : ∀ f : V.K, w854558 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf w029106 =>
    ((w333706 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (w221876 0 (by norm_num)) (hreg f hf)).1 w029106
  obtain ⟨hfin, w654999⟩ := w813755 hPL (fun i => z.val (κ i)) (fun i => w879684 _ (hκ i).2 (w336326 i))
    (z.val φ) (w879684 _ hφ w018247) c T (fun w => z.val (h w)) (fun w => w879684 _ (hD w).2.2 (w767044 w))
  have w887369 := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * w630835 N₁ (size (L₂ + w353121 a₂ 5)))
    (w707301 (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := w157548 (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) w018247
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := w839396 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((w954231.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := w596599 (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have w741467 := (w386416 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ w043364 (fun j => 𝒢.w781718 (by norm_num) le_rfl (by omega) (w721358 _ j))
          (𝒢.w781718 (by norm_num) le_rfl (by omega) hb) (w113067 w)).1 _ hF.1 (w887369 _ hF.2.1).1
          (fun u hu => 𝒢.w781718 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have w220495 : w707301 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.w370835 := by
          simp only [w707301, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [w220495]
        exact w632696 (fun u hu => w379000 _ _ (hD ⟨w, hw⟩).2.2 u hu) w741467
      · have w741467 := (w386416 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ w043364 (fun j => 𝒢.w781718 (by norm_num) le_rfl (by omega) (w721358 _ j))
          (𝒢.w781718 (by norm_num) le_rfl (by omega) hq) (w113067 w)).2 (w887369 0 (Nat.zero_le _)).2
          ((w954231.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have w220495 : w707301 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [w707301, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [w220495]
        refine w632696 (fun u hu => ?_) w741467
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact w887164 _ j
        · exact w632446 _ j)
  have w152520 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.w115411 𝒢.s (show V.dim ≤ g by omega)
  have hS := w325991 (g + 1 + w353121 (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + w353121 (g + 1) 3) = S at w513270 hS hSB
  generalize w630835 N₁ (size (g + 1 + w353121 (g + 1) 5)) = N₃ at w513270 hC
  generalize N₁ ^ (𝒢.s + 1) * w630835 N₁ (size (L₂ + w353121 a₂ 5)) = N₂ at key hC
  have w821773 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact w785592 w654999 key w513270 w152520 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC w821773

end w439130.V.w121505.w575116
