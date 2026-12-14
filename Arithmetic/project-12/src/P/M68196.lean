import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w931368

variable {k : Type} [Field k]

theorem w062979 [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have w181343 : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [w181343, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem w404671 {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ v137121 j) ∘ v137121 j = y := by
  funext i; simp [v137121]

def w516669 (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | w124057 p.2.1 p.2.2 (x ∘ v137121 p.1)}

def w445443 (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | w479730 p.2.1 p.2.2.1 p.2.2.2 (x ∘ v137121 p.1)}

theorem w188031 (N : ℕ) : v094498 k N =
    w516669 '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [v094498, w516669, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem w456895 : w018971 k =
    w445443 '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [w018971, w445443, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem w889143 {N : ℕ} (hN : 0 < N) :
    Set.InjOn (w516669 (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', w018422⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' w018422
  have w396909 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have w817848 : (![ζ, 1, 0, 0] ∘ v137121 j) ∈ w516669 (j', ζ', η') := by
    rw [← h]; show w124057 ζ η ((![ζ, 1, 0, 0] ∘ v137121 j) ∘ v137121 j)
    rw [w404671]; simp [w124057]
  have w108594 : (![0, 0, η, 1] ∘ v137121 j) ∈ w516669 (j', ζ', η') := by
    rw [← h]; show w124057 ζ η ((![0, 0, η, 1] ∘ v137121 j) ∘ v137121 j)
    rw [w404671]; simp [w124057]
  have hj : j = j' := by
    have hA := w817848.1
    fin_cases j <;> fin_cases j' <;> simp [v137121, Equiv.swap_apply_def] at hA ⊢ <;> exact w396909 hA
  subst hj
  have hA := w817848.1
  have hB := w108594.2
  simp only [w404671] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem w470622 [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : w479730 δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have w804162 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have w207706 : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * w804162
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (w207706 - y 2 ^ 8 * w804162 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem w955412 [CharZero k] [IsAlgClosed k] :
    Set.InjOn (w445443 (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, w472162, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ w472162 hβ' hγ'
  have w522544 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have w814361 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have w528902 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have w563792 : δ' ≠ 0 := by rintro rfl; norm_num at w472162
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have w747348 : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have w583709 : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have w716243 : w479730 δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have w655837 : w479730 δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination w747348
    · simp; linear_combination w583709
  have w128653 : r ^ 8 = 1 := by
    have := (w470622 hδ hβ hγ w716243 rfl).1; simpa using this
  have w735523 : s ^ 8 = -2 := by
    have := (w470622 hδ hβ hγ w716243 rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, w479730 δ β γ y → y ∘ v137121 j ∈ w445443 (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show w479730 δ β γ ((y ∘ v137121 j) ∘ v137121 j)
    rwa [w404671]
  have hj : j = j' := by
    have hA := w470622 w472162 hβ' hγ' (mem _ w716243) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [v137121, Equiv.swap_apply_def, w128653, w735523] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have w817848 := mem _ w716243
  have w108594 := mem _ w655837
  simp only [w445443, Set.mem_ofPred_eq, w404671] at w817848 w108594
  obtain ⟨w317265, a2'⟩ := w817848
  obtain ⟨w887293, w493100⟩ := w108594
  simp at w317265 a2' w887293 w493100
  have hr0 : r ≠ 0 := by rintro rfl; apply w814361; simpa using a2
  have w846707 : t ≠ 0 := by rintro rfl; apply w528902; simpa using w747348
  have w128421 : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * w747348 + δ * w887293
  have w223204 : (δ' - δ) * (δ' + δ) = 0 := by linear_combination w472162 - hδ
  rcases mul_eq_zero.1 w223204 with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have w518684 : β' ^ 2 = β ^ 2 := mul_right_cancel₀ w563792 (by linear_combination -w128421)
    have w307474 : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ w563792 (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + w317265 + s ^ 2 * w307474
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -w583709 + w493100 - u ^ 2 * w518684
    simp only [mul_eq_zero, w563792, hr0, w846707, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have w518684 : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ w522544 (by linear_combination -w128421)
    have w307474 : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ w522544 (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - w317265 - s ^ 2 * w307474
    simp only [mul_eq_zero, w522544, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * w518684 : β ^ 2 = 0) (pow_ne_zero 2 w814361)

theorem w870661 [CharZero k] : Disjoint (v094498 k 8) (w018971 k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have w396909 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have w522544 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have w528902 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have w817848 : (![ζ, 1, 0, 0] ∘ v137121 j) ∈ {x : Fin 4 → k | w479730 δ β γ (x ∘ v137121 j')} := by
    rw [← hC]; show w124057 ζ η ((![ζ, 1, 0, 0] ∘ v137121 j) ∘ v137121 j)
    rw [w404671]; simp [w124057]
  obtain ⟨e1, e2⟩ := w817848
  fin_cases j <;> fin_cases j' <;> simp [v137121, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end w931368

open w931368 in
theorem w931368 : w624524 := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, w870661⟩
  · rw [w188031, (w889143 hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      w062979 hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [w456895, w955412.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      w062979 two_pos (by norm_num), w062979 (by norm_num) (by norm_num)]
    norm_num

end w439130.w242815
