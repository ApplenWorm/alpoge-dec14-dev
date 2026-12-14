import P.M32218
import P.M22208

noncomputable section
namespace w439130.w335420
open NumberField Module Height MvPolynomial w439130.V w439130.V.w618655 w439130.V.w121505 w439130.v875870 w667230
open w439130.w966260.w930355 (v721114)
open w439130.V.w121505.w575116 (w667411)

namespace w966685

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


variable {F : Type} [Field F] [NumberField F]

open Classical in
def w846188 {ι : Type} (κ : ι → F) (φ : F) (b : w877358 F → ι) (T : Finset (w877358 F)) (x : T → ℝ) (w : w877358 F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem w512046 (hPL : w110534) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : w877358 F → ι) (T : Finset (w877358 F)) (x : T → ℝ) :
    (w846188 κ φ b T x).support.Finite ∧ ∑ᶠ w, w846188 κ φ b T x w =
      (∑ᶠ w : w877358 F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : w877358 F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : w877358 F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : w877358 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : w877358 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have w167635 : ∀ w, w846188 κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have w157548 : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [w157548, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [w846188, hl, hX, hw, ↓reduceDIte]
    · simp only [w846188, hl, hX, hw, ↓reduceDIte]
  have w558192 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have w004698 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have w636690 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (w558192 w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (w004698.union hBf).subset (Function.support_add _ _)
  have heq : w846188 κ φ b T x = fun w => A w + B w + X w := funext w167635
  refine ⟨heq ▸ (hAB.union w636690).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (w558192 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB w636690, finsum_add_distrib w004698 hBf, hsB, hXs, add_zero]

private theorem w863909 (hPL : w110534) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : w877358 F} {ℓ : ℝ} (hΦ : 𝒢.w746658 Φ N w ℓ) : 𝒢.w746658 Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, w513829, hle⟩ := hΦ
  refine ⟨u, hu, w513829, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end w966685

open w966685 in
theorem w873619 : w966685 := by
  intro hPL w634891 w333706 hLP w030833 hSR hCe hBC w386416 w252779 hCF hPG e err w927910
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨w604597, w337634, w310442, w378092⟩ := w136826 g
  have w341536 : ∀ m' ≤ g, (size (v538031 g) + 2) ^ (m' + 3) ≤ w953988 g := fun m' hm' => w493134 hm'
  have hframe := w893206 g n
  have w554453 := w597243 g n
  have w735844 : ∀ s' x, s' ≤ g → x ≤ 2 ^ w953988 g → s' + x ≤ v301926 g := fun _ _ h1 h2 => w133272 h1 h2
  have w927551 : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ v301926 g := fun _ _ h1 h2 => w672203 h1 h2
  have w784412 := w161788 g n
  have w044020 := w749680 g
  have hN : w630835 1 (size (g + 1 + w353121 (g + 1) 5)) = w991152 g := rfl
  unfold w815504
  generalize v538031 g = L₁ at hCF w337634 w378092 w341536 hframe w044020
  generalize w953988 g = β₁ at w341536 w554453 w735844
  generalize w362116 g n = β₀ at hframe w554453 w784412 ⊢
  generalize v301926 g = a₂ at w604597 w337634 w310442 w735844 w927551 ⊢
  generalize w991152 g = N₁ at hN ⊢
  by_cases hx : w536890 (e g β₀ (finrank ℚ F) + size (a₂ + w353121 a₂ 3)) (P.v080867 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have w200953 : w353121 a₂ 0 ≤ w353121 a₂ 3 := w220571 _ (by norm_num)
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
  have w917343 : ¬ w536890 (size (a₂ + w353121 a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (w211533 (by omega) (w107972 ▸ h'))
  have w697889 : ¬ w536890 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (w211533 (by omega) (w107972 ▸ h'))
  have w262821 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + w353121 a' k' ≤ a₂ + w353121 a₂ 3 →
      𝒢.w131981 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => w917343 ⟨H, hH,
      ⟨(w010845 hs).1.trans (w666759 h3), (w010845 hs).2.trans
        (Nat.pow_le_pow_right two_pos (w666759 h3))⟩, h0⟩⟩
  have w221876 : ∀ k', k' ≤ 4 → 𝒢.w131981 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    w262821 _ _ _ (by omega) le_rfl (by have := w220571 (g + 1) hk'; omega)
  have w428503 : 𝒢.w131981 (g + 1) 2 L₁ 3 := w262821 _ _ _ (by omega) (by omega) (by omega)
  have w686887 : 𝒢.w131981 a₂ 2 a₂ 3 := w262821 _ _ _ (by omega) le_rfl le_rfl
  have w372878 : 𝒢.w131981 a₂ 2 a₂ 0 := w262821 _ _ _ (by omega) le_rfl (by omega)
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
  have w313712 : ∀ i j, 𝒢.w799124 2 (g + 1 + w353121 (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := w439130.w966260.w930355.w633780
    have h1 := (w724196 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact w721358 i j)
      (w651659 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (w196851 le_rfl 1 (by norm_num)) (w102877 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | w854558 (size L₁) 𝒜.τ f} with hΦ
  have w362383 := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := w362383.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact w341536 V.dim (by omega)))
  have w297530 : ∀ f, w854558 g 𝒜.τ f → f ∈ Φ := fun f hf => w211533 w044020 hf
  have w220635 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := w313712 i j
    exact w211533 (w666759 w378092) ⟨H, hH, w010845 hs, h0⟩
  have w942945 : ∀ u ∈ Φ, 𝒢.w799124 2 L₁ u := fun u hu => by
    have hu' : w854558 (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) w428503
      (fun l => 𝒢.w781718 (by norm_num) le_rfl (by omega) (w721358 0 l)) 𝒜.w891976 u
      ⟨H, hH, w071623 le_rfl hb, h0⟩
  rcases w927910 F 𝒢 g (g + 1) L₁ β₀ w362383.1.toFinset (show V.dim ≤ g by omega) w428503 hframe
      ((Set.ncard_eq_toFinset_card Φ w362383.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos w554453)))
      (fun u hu => w942945 u (w362383.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex w697889
  have w954231 := w030833 k V q s 𝒜 w107538 w197245
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (w221876 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, w721358 i j⟩) w954231.1
  rw [hN] at hbc
  have hb1 : ∀ (w : w877358 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have w113067 : ∀ (w : w877358 F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← w525928]
      exact hi j
    rw [w525928]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have w916475 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have w513270 := w252779 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (w221876 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => w721358 i j) (fun i => ⟨w049252 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 w916475
    (fun i O hO l => (w954231.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    w113067
  rw [← w525928]
  have w018247 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have w336326 : ∀ i, κ i ≠ 0 := fun i => w049252 ⟨P.pt, hP i⟩ (hκ i).1
  have w879684 : ∀ f : V.K, w854558 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf w029106 =>
    ((w333706 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (w221876 0 (by norm_num)) (hreg f hf)).1 w029106
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.w370835 with w099048
  obtain ⟨hfin, w654999⟩ := w512046 hPL (fun i => z.val (κ i)) (fun i => w879684 _ (hκ i).2 (w336326 i))
    (z.val φ) (w879684 _ hφ w018247) b T x
  have key := hgf (w630835 N₁ (size (a₂ + w353121 a₂ 4)) *
      (N₁ ^ (g + 1) * w630835 N₁ (size (a₂ + w353121 a₂ 5))))
    (w846188 (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine w632696 (Φ := Φ) (fun u hu => w362383.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := w157548 (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) w018247
      by_cases hw : w ∈ T
      · have w188873 := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 w107538 K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ w197245 hK hφ (hκ _) w188873.1 w188873.2.1 w188873.2.2.1 w188873.2.2.2.1 w188873.2.2.2.2
        have w741467 := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ w372878 w362383.1 (w735844 _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.w781718 (by norm_num) le_rfl (by omega) (w942945 u hu))
          (fun i => w297530 _ (h𝒜.2 _ i)) (w297530 _ hφ) (w297530 _ (hκ _).2)
          (fun i => ⟨w297530 _ (w188873.2.2.2.2 i).1, w297530 _ (w188873.2.2.2.2 i).2⟩) hpf (w113067 w)
        have w220495 : w846188 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.w370835) := by
          simp only [w846188, hw, ↓reduceDIte, w099048]
        rw [w220495]
        exact w863909 hPL (dvd_mul_right _ _) w741467
      · have w741467 := (w386416 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ w686887
          (fun j => 𝒢.w781718 (by norm_num) le_rfl (by omega) (w721358 _ j))
          (𝒢.w781718 (by norm_num) le_rfl (by omega) hq) (w113067 w)).2
          (w927551 s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((w954231.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have w220495 : w846188 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [w846188, hw, ↓reduceDIte, hqv, add_zero]
        rw [w220495]
        refine w863909 hPL ?_ (w632696 (fun u hu => ?_) w741467)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact w297530 _ (h𝒜.2 _ i)
          · exact w220635 _ i)
  have w152520 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := w325991 (g + 1 + w353121 (g + 1) 3)
  have hSB := w784412
  generalize size (g + 1 + w353121 (g + 1) 3) = S at w513270 hS hSB
  generalize w630835 N₁ (size (g + 1 + w353121 (g + 1) 5)) = N₃ at w513270 ⊢
  generalize w630835 N₁ (size (a₂ + w353121 a₂ 4)) *
      (N₁ ^ (g + 1) * w630835 N₁ (size (a₂ + w353121 a₂ 5))) = N₂ at key ⊢
  have w821773 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact w785592 w654999 key w513270 w152520 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC w821773

end w439130.w335420
