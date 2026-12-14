module

public import P.M62262

@[expose] public section

noncomputable section

namespace w387988

open MvPolynomial w000119

namespace w804548

variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d) (β : F)

private def w941213 : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem w081292 : f.w941213.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem w770209 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.w633258 β (i + 1)) = aeval (f.w237381 x) (f.w633258 β i) := by
  rw [w464349, w595807, aeval_bind₁]
  rfl

private theorem w093423 (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.w237381 x) (f.w633258 β i) = 0) :
    f.w237381 x 1 * aeval x (pderiv 0 (f.w633258 β (i + 1))) =
        aeval (f.w237381 x) (pderiv 0 (f.w633258 β i)) * aeval x f.w941213 ∧
      f.w237381 x 0 * aeval x (pderiv 0 (f.w633258 β (i + 1))) =
        -(aeval (f.w237381 x) (pderiv 1 (f.w633258 β i)) * aeval x f.w941213) := by
  have h := w085167 (Ψ := f.form) (f.w749813 β i)
    (x := x) (y := f.w237381 x) (fun j => rfl) hT
  have hW : f.w237381 x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.w237381 x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.w941213 := by
    simp [w941213, w237381]
  rw [w464349, w595807]
  rwa [hW] at h

private theorem w245489 {i : ℕ} {a : AlgebraicClosure F}
    (h : f.w344686 β (i + 1) a) : aeval ![a, 1] f.w941213 ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.w237381 ![a, 1] ≠ 0 := by simpa using w913783 f 1 hx
  have hT : aeval (f.w237381 ![a, 1]) (f.w633258 β i) = 0 := by
    rw [← w770209]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.w093423 β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def w809976 (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (w754557 (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (w754557 (f.form 1)).map (algebraMap F _)

private theorem w373772 (a δ : AlgebraicClosure F) :
    (f.w809976 a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [w809976, Polynomial.eval_map_algebraMap, w250685]

private theorem w026209 (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.w809976 a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [w809976, Polynomial.derivative_map, w006758, Polynomial.eval_map_algebraMap,
    w250685]

private theorem w004144 {a δ : AlgebraicClosure F}
    (hδ : (f.w809976 a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.w237381 ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [w373772, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.w863547 ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [w237381, h0, mul_comm]

private theorem w898146 {a a' δ : AlgebraicClosure F}
    (h : (f.w809976 a).IsRoot δ) (h' : (f.w809976 a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.w004144 h
  obtain ⟨-, hy'⟩ := f.w004144 h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem w569827 {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.w344686 β i a)
    (hβ : (f.w809976 a).eval (algebraMap F _ β) ≠ 0)
    (w854758 : ∀ δ, f.w515822 β (i + 1) δ → aeval ![δ, 1] f.w941213 ≠ 0)
    (hδ : (f.w809976 a).IsRoot δ) : f.w344686 β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.w004144 hδ
  have w269974 : ∀ s, aeval ![δ, 1] (f.w633258 β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.w633258 β s) := fun s => by
    rw [w770209, hy, w465852 (f.w749813 β s)]
  have w623877 : f.w515822 β (i + 1) δ := by
    refine ⟨by rw [w269974, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [w633258, w014778, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [w269974]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨w623877, fun h0 => ?_⟩
  have hT : aeval (f.w237381 ![δ, 1]) (f.w633258 β i) = 0 := by
    rw [← w770209]
    exact w623877.1
  have h1 := (f.w093423 β i _ hT).1
  rw [h0, mul_zero, hy,
    w465852 ((f.w749813 β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (w854758 δ w623877) h1.symm

private theorem w237717 (a : AlgebraicClosure F) :
    (f.w809976 a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [w809976, w257766 (f.homogeneous _), h]

private theorem w334706 {a : AlgebraicClosure F}
    (htop : (f.w809976 a).coeff d ≠ 0)
    (w585416 : ∀ δ, (f.w809976 a).IsRoot δ →
      (Polynomial.derivative (f.w809976 a)).eval δ ≠ 0) :
    (f.w809976 a).roots.Nodup ∧ (f.w809976 a).roots.card = d := by
  classical
  have hle : (f.w809976 a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact w304835 (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact w304835 (f.homogeneous 1)
  have w713276 : f.w809976 a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.w809976 a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) w713276).1 (by omega)
    exact w585416 δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem w316591 {a δ : AlgebraicClosure F}
    (hδ : (f.w809976 a).IsRoot δ) :
    aeval ![δ, 1] f.w941213 =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.w809976 a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [w373772, sub_eq_zero] at this
  rw [w026209]
  simp only [w941213, map_sub, map_mul, h0]
  ring

private theorem w107464 (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.w344686 β i a)
    (hβ : ∀ a ∈ s, (f.w809976 a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.w809976 a).coeff d ≠ 0)
    (w854758 : ∀ δ, f.w515822 β (i + 1) δ → aeval ![δ, 1] f.w941213 ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.w344686 β (i + 1) δ := by
  classical
  have w432456 : ∀ a ∈ s, ∀ δ, (f.w809976 a).IsRoot δ → f.w344686 β (i + 1) δ :=
    fun a ha δ hδ => f.w569827 β (hs a ha) (hβ a ha) w854758 hδ
  have hcard : ∀ a ∈ s, (f.w809976 a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.w334706 (htop a ha) fun δ hδ h0 =>
      w854758 δ (w432456 a ha δ hδ).1 (by rw [f.w316591 hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.w809976 a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ w713276
      refine Finset.disjoint_left.2 fun δ h h' => w713276 ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.w898146 h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact w432456 a ha δ h.2

private theorem w446029 {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.w689194 β i x) (w623877 : ∀ s < i, aeval x (f.w633258 β s) ≠ 0) :
    f.w344686 β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.w749813 β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, w465852 hG] at h0
  rw [hx, w465852 hG.pderiv] at hk
  have w918091 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨w918091, fun s hs hz => w623877 s hs ?_⟩, fun w579870 => ?_⟩
  · rw [hx, w465852 (f.w749813 β s), hz, mul_zero]
  · have he := w956203 hG ![x 0 / x 1, 1]
    rw [w918091, mul_zero, w579870, mul_zero, zero_add] at he
    have w681963 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.w633258 β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [w579870])
    · exact hk (by simp [w681963])

private theorem w222826 {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.w633258 β i) = 0) (hxs : ∀ s < i, aeval x (f.w633258 β s) ≠ 0)
    (w931535 : aeval y (f.w633258 β j) = 0) (w336925 : ∀ s < j, aeval y (f.w633258 β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.w633258 β s) = 0 ↔ aeval x (f.w633258 β s) = 0 := fun s => by
    rw [hyx, w465852 (f.w749813 β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact w336925 i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 w931535)

private theorem w584786 {v : Fin 2 → AlgebraicClosure F} (w573381 : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => w573381 (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end w804548

namespace w206840

open w804548

theorem w929255 : w918055 := by
  classical
  intro w093471 F _ _ d f β hd w266278
  choose x hx0 hxs hxf using w093471 F d f β hd w266278
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.w222826 β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have w309297 : ∀ i, x i 1 ≠ 0 → f.w344686 β i (x i 0 / x i 1) := fun i hi =>
    f.w446029 β hi (hxs i) (hxf i)
  have hV : w754557 f.w941213 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.w245489 β (w309297 _ hj) (by rw [← w250685, h, map_zero])
  have w713276 : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.w237381 v ≠ 0 := fun v w573381 => by
    simpa using w913783 f 1 w573381
  set E : Finset (AlgebraicClosure F) :=
    {f.w237381 ![algebraMap F _ β, 1] 0 / f.w237381 ![algebraMap F _ β, 1] 1,
      f.w237381 ![1, 0] 0 / f.w237381 ![1, 0] 1} ∪
      ((w754557 f.w941213).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with w730890
  clear_value E
  have w155328 : E.card ≤ 2 * d + 1 := by
    rw [w730890]
    have w795580 := w304835 f.w081292
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := w754557 f.w941213)))
    have := Finset.card_le_two (a := f.w237381 ![algebraMap F _ β, 1] 0 /
      f.w237381 ![algebraMap F _ β, 1] 1) (b := f.w237381 ![1, 0] 0 / f.w237381 ![1, 0] 1)
    omega
  have w926297 : ∀ a, a ∉ E →
      (f.w809976 a).eval (algebraMap F _ β) ≠ 0 ∧ (f.w809976 a).coeff d ≠ 0 := by
    intro a w931121
    constructor
    · intro h0
      rw [w373772] at h0
      have := w584786 (w713276 _ fun h => by simpa using congrFun h 1) h0
      exact w931121 (w730890 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [w237717] at h0
      have := w584786 (w713276 _ fun h => by simpa using congrFun h 0) h0
      exact w931121 (w730890 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have w114882 : ∀ δ, aeval ![δ, 1] f.w941213 = 0 → δ ∈ E := fun δ h0 =>
    w730890 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, w250685]; exact h0⟩))
  have w424931 : ∀ j, (∀ e ∈ E, ¬ f.w515822 β j e) → (∀ e ∈ E, ¬ f.w515822 β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.w344686 β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.w344686 β (j + 1) δ := fun j hj hj1 s hs =>
    f.w107464 β hd hs
      (fun a ha => (w926297 a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (w926297 a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (w114882 δ h0) hδ)
  set w757149 := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.w515822 β j e with w373821
  clear_value w757149
  have w554118 : w757149.card ≤ 2 * d + 2 := by
    have hsub : w757149 ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.w515822 β j e := by
      intro j hj
      obtain ⟨w693883, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (w373821 ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨w693883, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨w693883, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.w515822 β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.w515822 β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.w163245 β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, w150941⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ w757149 := by
    by_contra! h
    choose j hj1 hj2 w246939 using h
    have hsub : Finset.range (2 * d + 3) ⊆ w757149.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', w246939 m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have w112801 : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.w515822 β j e := fun j hj1 hj2 => by
    have w693883 : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => w150941 j hj1 hj2 (w373821 ▸ Finset.mem_filter.2 ⟨w693883, Or.inl h⟩),
      fun e he h => w150941 j hj1 hj2 (w373821 ▸ Finset.mem_filter.2 ⟨w693883, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, w586492⟩ := w112801 i le_rfl (by omega)
  have g1 := (w112801 (i + 1) (by omega) (by omega)).2
  have g2 := (w112801 (i + 1 + 1) (by omega) (by omega)).2
  have w731638 := (w112801 (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := w424931 i w586492 g1 {x i 0 / x i 1} (by simpa using w309297 i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := w424931 (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := w424931 (i + 1 + 1) g2 w731638 s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end w206840

end w387988
