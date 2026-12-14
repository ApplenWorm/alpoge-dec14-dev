module
public import P.M72428

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial IntermediateField

namespace w261752

def w487311 (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem w221266 (G : ℕ → ℕ) : Monotone (w487311 G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem w182951 (G : ℕ → ℕ) (b : ℕ) : G b ≤ w487311 G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def w386924 (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem w162380 {σ : Type} (c : ℤ) : w526300 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold w526300
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem w590418 {X : ℕ} {σ : Type} : v721114 X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, w162380]
  simp

theorem w354196 {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : v721114 X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold w526300
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem w677033 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : v721114 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [w162380]; exact h⟩

theorem w920146 (hSC : w689631) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : v721114 X a P) (hab : a ≤ b) : v721114 X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem w828061 (hSC : w689631) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), v721114 X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using w590418 (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (w354196 hX (f 0)) (w828061 hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem w127020 {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : v489348 X n (1 : w658516 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem w785669 (w928473 : w287648) {X a n s : ℕ} {K : w246491 s} {f : K} (hX : 2 ≤ X) (h : w046834 X a f)
    (han : a ≤ n) : w046834 X n f := by
  obtain ⟨y, z, hy, hz, w419095, sz, w333658, e⟩ := h
  exact ⟨y, z, hy, hz, (w928473 s X a n y y hX).1 w419095 han, (w928473 s X a n z z hX).1 sz han, w333658, e⟩

theorem w731671 {X n s : ℕ} {K : w246491 s} (hX : 2 ≤ X) : w046834 X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, w127020 hX n, w127020 hX n, one_ne_zero,
    by simp⟩

theorem w041452 {K : Type} [Field K] (a : K) : w892626 a ≠ 0 := by
  unfold w892626
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem w767764 {X n s : ℕ} {K : w246491 s} (hX : 2 ≤ X) {a : K} (h : w046834 X n a) : w046834 X n (w892626 a) := by
  unfold w892626
  split_ifs
  · exact w731671 hX
  · exact h

theorem w243698 (w928473 : w287648) {X s : ℕ} (hX : 2 ≤ X) (K : w246491 s) (i : Fin s) :
    w577011 K i ≠ 0 ∧ w046834 X 1 (w577011 K i) := by
  have hcoe : ((v671116 (MvPolynomial.X i) : w658516 s) : w384117 s) =
      algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (w932981 s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (w222586 s) (w932981 s))).mpr (X_ne_zero i)),
    v671116 (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (w928473 s X 1 1 0 0 hX).2.2.2.2.1 _ (w354196 hX i), w127020 hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem w919113 {s : ℕ} (Θ : w658516 s) : IsIntegral (w932981 s) (Θ : w384117 s) :=
  IsIntegral.tower_top (A := w932981 s) (Θ.2 : IsIntegral (w222586 s) (Θ : w384117 s))

theorem w662883 {s : ℕ} (Θ : w658516 s) : FiniteDimensional (w932981 s) (w947883 Θ) :=
  IntermediateField.adjoin.finiteDimensional (w919113 Θ)

theorem w225434 {s : ℕ} (Θ : w658516 s) :
    Module.finrank (w932981 s) (w947883 Θ) ≤ (minpoly (w222586 s) Θ).natDegree := by
  have hΘ : IsIntegral (w222586 s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (w919113 Θ)]
  have h0 : Polynomial.aeval (Θ : w384117 s) ((minpoly (w222586 s) Θ).map (algebraMap (w222586 s) (w932981 s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (w658516 s).val Θ (minpoly (w222586 s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (w932981 s) (Θ : w384117 s)).natDegree
      ≤ ((minpoly (w222586 s) Θ).map (algebraMap (w222586 s) (w932981 s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (w222586 s) Θ).natDegree := hm.natDegree_map _

theorem w920873 (hSC : w689631) (w928473 : w287648) {F V : ℕ → ℕ}
    (hF : w945755 F) (hV : w552547 V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : w647568 X b₀ s d t c) (𝒟 : w297992 (w947883 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : w295194 𝒟 (w342508 𝔽.w579535 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : w747716 d s S) :
    𝒯.v220501 φ ≠ 0 ∧ w046834 X (w386924 F V b) (𝒯.v220501 φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : w386924 F V b = B₂ := by rw [w386924, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (w932981 s) (w947883 𝔽.Θ) := w662883 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (w932981 s) (w947883 𝔽.Θ) ≤ n := fun n hn =>
    (w225434 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have w807590 := fun n (hn : b ≤ n) => hF X n s (w947883 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have w856598 : b ≤ B₀ := by omega
  have w931102 : b ≤ B₁ := by omega
  have w468574 : b ≤ B₂ := by omega
  have w205353 : F B₀ ≤ B₁ := by omega
  have w604514 : F B₁ ≤ B₂ := by omega
  have w325335 : 𝔽.χ (𝔽.g₀ : w658516 s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have w249795 : (𝔽.g₀ : w658516 s) ≠ 0 := fun h => hg0 (by rw [← w325335, h, map_zero])
  have w822889 : ((𝔽.g₀ : w658516 s) : w384117 s) = (𝔽.g₀ : w384117 s) := map_intCast (w658516 s).val 𝔽.g₀
  have w663367 : (𝔽.g₀ : w384117 s) ≠ 0 := by
    intro h
    apply w249795
    apply Subtype.ext
    rw [w822889, h]
    rfl
  have w836811 : ∀ i, ((𝔽.conj i : w947883 𝔽.Θ) : w384117 s) = (𝔽.y i : w384117 s) / (𝔽.g₀ : w384117 s) := by
    intro i
    show (w947883 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : w947883 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : w384117 s) / 𝔽.g₀ = 0 := by
      rw [← w836811]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact w663367 h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : w384117 s) / 𝔽.g₀ = 1 := by
      rw [← w836811]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq w663367] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : w658516 s) := Subtype.ext (h1.trans w822889.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, w325335] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have w452210 : v489348 X b₀ (𝔽.g₀ : w658516 s) := by
    have h := (w928473 s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (w677033 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have w473183 : ∀ i, w046834 X B₀ (𝔽.conj i) := fun i => w785669 w928473 hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [w822889]; exact intCast_mem _ _, (𝔽.hy i).2.1, w452210, w249795,
      by rw [w836811, w822889, div_mul_cancel₀ _ w663367]⟩ (by omega)
  have w138752 : v489348 X 0 𝔽.ζ := by
    intro χ' r _ _
    have w462571 : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp w462571)
  have w110550 : w046834 X 0 𝔽.w579535 :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (w947883 𝔽.Θ), w138752, w127020 hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have w396909 : 𝔽.w579535 ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : w384117 s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have w721131 : ∀ j, w577011 (w947883 𝔽.Θ) j ≠ 0 ∧ w046834 X B₀ (w577011 (w947883 𝔽.Θ) j) := fun j =>
    ⟨(w243698 w928473 hX _ j).1, w785669 w928473 hX (w243698 w928473 hX _ j).2 (by omega)⟩
  have w107972 : ∀ a : v719381 d, w342508 𝔽.w579535 𝔽.conj a ≠ 0 ∧ w046834 X B₀ (w342508 𝔽.w579535 𝔽.conj a) :=
    fun a => ⟨w041452 _, w785669 w928473 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : v719381 d, w892626 (a.v929462 𝔽.w579535 𝔽.conj) ≠ 0 ∧ w046834 X B₀ (w892626 (a.v929462 𝔽.w579535 𝔽.conj)) :=
    fun a => ⟨w041452 _, w785669 w928473 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (v719381 d)) (i : Fin s),
      w109198 (w342508 𝔽.w579535 𝔽.conj) β i ≠ 0 ∧ w046834 X B₀ (w109198 (w342508 𝔽.w579535 𝔽.conj) β i) := by
    intro β i
    unfold w109198
    cases β i with
    | none => exact w721131 i
    | some a => exact w107972 a
  have w107963 : ∀ (β : Fin s → Option (v719381 d)) (j : Fin s) (o : Option (Fin s)),
      w046834 X B₀ (w640233 (w342508 𝔽.w579535 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (w721131 j).2
    | some i => exact (hframe β i).2
  have w482206 : ∀ (β : S) (o : Option (Fin s)), v721114 X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    w920146 hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.w783438 β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), w046834 X B₂
      (w892626 (aeval (w640233 (w342508 𝔽.w579535 𝔽.conj) (β : Fin s → Option (v719381 d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (w807590 B₀ w856598).2.2 (Option (Fin s)) (w640233 (w342508 𝔽.w579535 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (w107963 β (𝒯.pos β))
      (w482206 β o)
    exact w785669 w928473 hX (w767764 hX ((w807590 B₁ w931102).1 _ (w785669 w928473 hX hE w205353)).1) (by omega)
  have hderiv : ∀ i j, w046834 X B₂ (w892626 (𝒟.D j (𝔽.conj i))) := fun i j =>
    w785669 w928473 hX (w767764 hX (((w807590 B₀ w856598).1 _ (w473183 i)).2 j)) (by omega)
  have hsub : ∀ i, w046834 X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : v721114 X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      w920146 hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 w590418
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (w354196 hX 0))) (by omega)
    have h := (w807590 B₀ w856598).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => w473183 i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact w785669 w928473 hX h (by omega)
  have w235963 : ∀ β : S,
      (∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i) / 𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β) ≠ 0 ∧
      w046834 X B₂ ((∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i) /
        𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i) =
        aeval (w109198 (w342508 𝔽.w579535 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have w728137 : w046834 X (F B₀) (∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i) := by
      rw [hP]
      exact (w807590 B₀ w856598).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (w920146 hSC hX (w828061 hSC hX s id) (by omega))
    have w557112 : w046834 X (F B₀) (𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β)) :=
      (w807590 B₀ w856598).2.1 _ (fun a => (hframe β a).2)
    have hinv : w046834 X B₁ (𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β))⁻¹ :=
      ((w807590 B₁ w931102).1 _ (w785669 w928473 hX w557112 w205353)).1
    have w184743 : v721114 X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      w920146 hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (w354196 hX 0) (w354196 hX 1)) (by omega)
    have hq : (∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i) / 𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β) =
        aeval ![∏ i, w109198 (w342508 𝔽.w579535 𝔽.conj) β i, (𝒟.det (w109198 (w342508 𝔽.w579535 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.w783438 β).1, ?_⟩
    rw [hq]
    refine w785669 w928473 hX ((w807590 B₁ w931102).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ w184743) w604514
    intro i
    fin_cases i
    · exact w785669 w928473 hX w728137 w205353
    · exact hinv
  have w137697 : ∀ ψ, 𝒯.v220501 (false, ψ) ≠ 0 ∧ w046834 X B₂ (𝒯.v220501 (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(w721131 j).1, w785669 w928473 hX (w721131 j).2 (by omega)⟩
    · exact ⟨(w107972 a).1, w785669 w928473 hX (w107972 a).2 (by omega)⟩
    · exact ⟨(hbase a).1, w785669 w928473 hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, w785669 w928473 hX (w473183 i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨w041452 _, hderiv i j⟩
    · exact ⟨w396909, w785669 w928473 hX w110550 (Nat.zero_le _)⟩
    · simp only [w295194.v220501, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨w041452 _, hpd β none⟩
      · exact ⟨w041452 _, hpd β (some (𝒯.pos β))⟩
      · exact w235963 β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact w137697 ψ
  · have h : 𝒯.v220501 (true, ψ) = (𝒯.v220501 (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (w137697 ψ).1, ((w807590 B₂ w468574).1 _ (w137697 ψ).2).1⟩

end w261752

open w261752 in
theorem w015925 : w231533 := by
  rintro hSC w928473 ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨w386924 (w487311 G₁) (w487311 G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (w221266 G₁) (w182951 G₁)
  have hV := hG₂ _ (w221266 G₂) (w182951 G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := w920873 hSC w928473 hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, w785669 w928473 hX hfr (hle b)⟩

end w439130.w966260.w930355
