import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w869680

theorem w704763 {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section w678096
variable {F : Type} [Field F]

theorem w026877 {N M : ℕ} {L : List F} (h : N ≤ M) : w111896 N L ⊆ w111896 M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem w594253 {L : List F} {x : F} (hx : x ∈ L) : x ∈ w111896 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem w914102 {L : List F} (N : ℕ) : (1 : F) ∈ w111896 N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem w578109 {N : ℕ} {L : List F} {g : F} (hg : g ∈ w111896 N L) : g⁻¹ ∈ w111896 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem w108862 {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ w111896 N L)
    (hh : h ∈ w111896 M L) (h0 : g * h ≠ 0) : g * h ∈ w111896 (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', w681963, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have w767044 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := w681963 i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra w713276
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ w713276])
      have h2 : e' i = 0 := by
        by_contra w713276
        exact w767044 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ w713276])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end w678096

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def v208099 (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ w111896 N (w083519 D δ a ζ), f w = w g ∧ f w' = w' g

def w328365 (b : Fin 4 → F) : Prop := ∃ k i, b = w021641 k (w002935 ζ i a)

variable {D w w' δ a ζ}

theorem w408769 (b : Fin 4 → F) (i : Fin 4) : v132842 D b i i = 0 := by simp [v132842]

theorem w610323 (i j : Fin 4) : v132842 D a i j ∈ w083519 D δ a ζ := by
  simp only [w083519, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem w352834 (j : Fin 4) : a j ∈ w083519 D δ a ζ := by
  simp only [w083519, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem w769542 : (2 : F) ∈ w083519 D δ a ζ := by
  simp [w083519]

theorem w720299 {b : Fin 4 → F} (hb : w328365 a ζ b) : ∀ x ∈
    ([v641011 b, w163276 D δ b, w104755 D δ b, w409785 D δ b, w409785 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (m768693 D δ b)), x ∈ w083519 D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold w083519
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem w647756 {N : ℕ} (hN : 1 ≤ N) : v208099 D w w' δ a ζ N fun _ => 0 :=
  ⟨v132842 D a 0 0, w026877 hN (w594253 (w610323 0 0)), by simp [w408769],
    by simp [w408769]⟩

theorem w628979 (N : ℕ) : v208099 D w w' δ a ζ N fun _ => 1 :=
  ⟨1, w914102 N, by simp, by simp⟩

theorem w645148 {N M : ℕ} {f : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f) (h : N ≤ M) :
    v208099 D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, w026877 h hg, h1, h2⟩

theorem w420104 {x : F} (hx : x ∈ w083519 D δ a ζ) : v208099 D w w' δ a ζ 1 fun v => v x :=
  ⟨x, w594253 hx, rfl, rfl⟩

theorem w554532 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hN : 1 ≤ N) : v208099 D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', w791086, w376330⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, w617143, w020316⟩ := w647756 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, w791086, ← Valuation.map_mul, h0, Valuation.map_zero]; exact w617143
    · show f w' * h w' = w' z
      rw [e2, w376330, ← Valuation.map_mul, h0, Valuation.map_zero]; exact w020316
  · exact ⟨g * g', w108862 hg hg' h0, by simp only [e1, w791086, Valuation.map_mul],
      by simp only [e2, w376330, Valuation.map_mul]⟩

theorem w250863 {N : ℕ} {f : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f) :
    v208099 D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, w578109 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem w635317 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hN : 1 ≤ N) : v208099 D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using w554532 hf (w250863 hh) hN

theorem w244435 {N : ℕ} {f : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : v208099 D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := w554532 ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem w795996 {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) : v208099 D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, w026877 (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, w026877 (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem w899511 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem w091447 [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def w794211 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem w843475 (k j : Fin 4) (x : Fin 4 → F) : w021641 k x j = x (w794211 k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem w437924 (k k' j : Fin 4) : w794211 k' (w794211 k j) = w794211 (w794211 k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem w099954 (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ w002935 ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem w110277 [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨w091447 hζ, w899511 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem w060684 {b : Fin 4 → F} (hb : w328365 a ζ b) (k : Fin 4) : w328365 a ζ (w021641 k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨w794211 k' k, i, funext fun j => by simp only [w843475, w437924]⟩

theorem w533875 : w328365 a ζ a := ⟨0, 0, rfl⟩

theorem w642780 (q : Fin 3 × Bool) : w328365 a ζ (v157470 a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem w083243 (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : w328365 a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := w099954 (a := a) (ζ := ζ) i (w794211 k j)
  refine ⟨sf i (w794211 k j), fun v => ?_⟩
  rw [w843475, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [w899511 hζ v, one_mul]

theorem w142055 [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : w328365 a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (v132842 D b i j) = v (v132842 D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := w099954 (a := a) (ζ := ζ) l (w794211 k i)
  obtain ⟨c2, w009678, e2⟩ := w099954 (a := a) (ζ := ζ) l (w794211 k j)
  refine ⟨sf l (w794211 k i), sf l (w794211 k j), fun v => ?_⟩
  simp only [v132842, w843475, e1, e2]
  exact w110277 hζ hc1 w009678 _ _ v

end Zeta

section w478512
variable (H : ∀ g ∈ w982453 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem v387518 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', w791086, w376330⟩ := hh
  rw [e1, e2, w791086, w376330]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v w573381 =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm w573381 zero_le'))
  by_cases w918091 : g' = 0
  · simp only [w918091, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ w111896 200 (w083519 D δ a ζ) :=
    w026877 hNM (w108862 hg (w578109 hg') (mul_ne_zero h0 (inv_ne_zero w918091)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 w918091
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 w918091
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem w425173 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, v387518 H hh hf (by omega)]

theorem w211479 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, v387518 H hf hh hNM, v387518 H hh hf (by omega)]

theorem w739131 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    v208099 D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := v387518 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, w026877 (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, w026877 (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem w968009 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : v208099 D w w' δ a ζ N f)
    (hh : v208099 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    v208099 D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := v387518 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, w026877 (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, w026877 (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem w124081 {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, v208099 D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    v208099 D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, w802658⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have w069362 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (v387518 H (hf i) (hf i0) hN).1 (w802658 i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => w802658 i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => w069362 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end w478512

section w289150
variable [CharZero F] (H : ∀ g ∈ w982453 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem w599429 : v208099 D w w' δ a ζ 1 fun v => v 2 := w420104 w769542

theorem w146086 : v208099 D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := w244435 (w599429 (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : w328365 a ζ b)
include H hζ hb

theorem w372915 (j : Fin 4) : v208099 D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := w083243 hζ hb j
  exact ⟨a j', w594253 (w352834 j'), hj w, hj w'⟩

theorem w816372 (i j : Fin 4) : v208099 D w w' δ a ζ 1 fun v => v (v132842 D b i j) := by
  obtain ⟨i', j', hj⟩ := w142055 (D := D) hζ hb i j
  exact ⟨v132842 D a i' j', w594253 (w610323 i' j'), hj w, hj w'⟩

theorem w137838 : v208099 D w w' δ a ζ 1 fun v => n746359 v b :=
  w124081 H (fun i v => v (b i)) (fun i => w372915 H hζ hb i) (by norm_num)

theorem w501370 : v208099 D w w' δ a ζ 2 fun v => e721402 v b :=
  w645148 (w635317 (w739131 H (w372915 H hζ hb 0) (w372915 H hζ hb 1) (by norm_num))
    (w137838 H hζ hb) (by norm_num)) (by norm_num)

theorem w497088 : v208099 D w w' δ a ζ 9 fun v => o097893 v b :=
  w645148 (w635317 (w420104 (w720299 hb _ (by simp)))
    (w244435 (w137838 H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem w409869 : v208099 D w w' δ a ζ 3 fun v => w153357 D v b :=
  w645148 (w635317 (w816372 H hζ hb 0 1) (w244435 (w137838 H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem w094315 (k : Fin 4) : v208099 D w w' δ a ζ 4 fun v => w544947 D v δ b k :=
  w645148 (w635317 (w420104 (w720299 hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (w244435 (w137838 H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem w879889 : v208099 D w w' δ a ζ 4 fun v => w874362 D v δ b :=
  w124081 H (fun k v => w544947 D v δ b k) (fun k => w094315 H hζ hb k) (by norm_num)

theorem w840475 : v208099 D w w' δ a ζ 3 fun v => f670928 D v b :=
  w645148 (w635317 (w124081 H (fun (q : Fin 4 × Fin 4) v => v (v132842 D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => w816372 H hζ hb q.1 q.2) (by norm_num))
    (w244435 (w137838 H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem w802801 : v208099 D w w' δ a ζ 3 fun v => o153732 D v b :=
  w645148 (w635317 (w739131 H (w816372 H hζ hb 0 1) (w816372 H hζ hb 2 3) (by norm_num))
    (w244435 (w137838 H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem w432426 : v208099 D w w' δ a ζ 2 fun v => v081207 v b :=
  w645148 (w635317 (w968009 H
    (w739131 H (w372915 H hζ hb 0) (w372915 H hζ hb 1) (by norm_num))
    (w739131 H (w372915 H hζ hb 2) (w372915 H hζ hb 3) (by norm_num)) (by norm_num))
    (w137838 H hζ hb) (by norm_num)) (by norm_num)

theorem w973651 : v208099 D w w' δ a ζ 56 fun v => p531163 D v b :=
  w645148 (w635317
    (w554532 (w244435 (w840475 H hζ hb) (by norm_num) 3) (w244435 (w497088 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (w554532 (w244435 (w501370 H hζ hb) (by norm_num) 3)
      (w739131 H (w497088 H hζ hb) (w554532 w146086 (w244435 (w501370 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem w668448 : v208099 D w w' δ a ζ 56 fun v => w211410 D v δ b :=
  w645148 (w739131 H
    (w739131 H (w244435 (w554532 (w802801 H hζ hb) (w840475 H hζ hb) (by norm_num)) (by norm_num) 1)
      (w973651 H hζ hb) (by norm_num))
    (w795996 (fun v => o097893 v b < e721402 v b ^ 8)
      (w425173 H (w497088 H hζ hb) (w244435 (w501370 H hζ hb) (by norm_num) 7) (by norm_num))
      (w244435 (w420104 (w720299 hb _ (by simp))) le_rfl 1) (w647756 le_rfl))
    (by norm_num)) (by norm_num)

theorem w599779 : v208099 D w w' δ a ζ 2 fun v => w743370 D v δ b :=
  w645148 (w554532 (w137838 H hζ hb)
    (w795996 (fun v => v (b 0) = n746359 v b)
      (w211479 H (w372915 H hζ hb 0) (w137838 H hζ hb) (by norm_num))
      (w420104 (w720299 hb _ (by simp)))
      (w795996 (fun v => v (b 2) = n746359 v b)
        (w211479 H (w372915 H hζ hb 2) (w137838 H hζ hb) (by norm_num))
        (w420104 (w720299 hb _ (by simp))) (w420104 (w720299 hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem w737814 : v208099 D w w' δ a ζ 2 fun v => w130820 D v δ b :=
  w124081 H (fun k v => w743370 D v δ (w021641 k b)) (fun k => w599779 H hζ (w060684 hb k))
    (by norm_num)

theorem w901493 : v208099 D w w' δ a ζ 6 fun v => w359541 D v δ b :=
  w645148 (w795996 (fun v => w211410 D v δ b ≤ (v 2 * (e721402 v b * f670928 D v b) ^ 2) ^ 2)
    (v387518 H (w668448 H hζ hb) (w244435 (w554532 w599429 (w244435 (w554532 (w501370 H hζ hb)
      (w840475 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (w554532 (w802801 H hζ hb) (w840475 H hζ hb) (by norm_num)) (w737814 H hζ hb)) (by norm_num)

theorem w362247 : w022940 D w δ b ↔ w022940 D w' δ b := by
  have e1 := w425173 H (w501370 H hζ hb) (w628979 1) (by norm_num)
  have hac : w328365 a ζ (w023256 b) := w060684 hb 2
  unfold w022940
  by_cases h : e721402 w b < 1
  · have h' : e721402 w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (w425173 H (w409869 H hζ hb) (w554532 (w501370 H hζ hb) (w840475 H hζ hb) (by norm_num))
        (by norm_num))
      (w425173 H (w094315 H hζ hb 2) (w554532 (w501370 H hζ hb) (w840475 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ e721402 w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (w211479 H (w501370 H hζ hac) (w628979 1) (by norm_num))
      (and_congr (w425173 H (w497088 H hζ hb) (w628979 1) (by norm_num))
        (and_congr (w425173 H (w802801 H hζ hb) (w840475 H hζ hb) (by norm_num))
          (w425173 H (w879889 H hζ hb) (w840475 H hζ hb) (by norm_num))))

theorem w752718 : w623087 w b ↔ w623087 w' b :=
  w425173 H (w497088 H hζ hb) (w554532 w146086 (w244435 (w432426 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end w289150

end Rep

end w869680

open w869680

theorem w869680 : w156162 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, w328365 a ζ (v157470 a ζ q) := w642780
  have hR : ∀ q, w022940 D w δ (v157470 a ζ q) ↔ w022940 D w' δ (v157470 a ζ q) := fun q => w362247 H hζ (hch q)
  have hE : ∀ q, e721402 w (v157470 a ζ q) < 1 ↔ e721402 w' (v157470 a ζ q) < 1 := fun q =>
    w425173 H (w501370 H hζ (hch q)) (w628979 1) (by norm_num)
  have hxi : v208099 D w w' δ a ζ 200 fun v => w486531 D v δ a ζ := by
    by_cases h1 : ∃ q, w022940 D w δ (v157470 a ζ q)
    · have w860464 : ∃ q, w022940 D w' δ (v157470 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = w860464.choose := w704763 hR h1 w860464
      obtain ⟨g, hg, e1, e2⟩ := w668448 H hζ (hch h1.choose)
      refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
      · show w486531 D w δ a ζ = w g
        rw [w486531, dif_pos h1]; exact e1
      · show w486531 D w' δ a ζ = w' g
        rw [w486531, dif_pos w860464, ← hc]; exact e2
    · have w860464 : ¬ ∃ q, w022940 D w' δ (v157470 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (v157470 a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (v157470 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := w704763 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := w244435 (w739131 H
          (w554532 (w409869 H hζ (hch h2.choose)) (w840475 H hζ w533875) (by norm_num))
          (w244435 (w094315 H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
        · show w486531 D w δ a ζ = w g
          rw [w486531, dif_neg h1, dif_pos h2]; exact e1
        · show w486531 D w' δ a ζ = w' g
          rw [w486531, dif_neg w860464, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (v157470 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := w244435 (w739131 H (w840475 H hζ w533875)
          (w879889 H hζ w533875) (by norm_num)) (by norm_num) 3
        refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
        · show w486531 D w δ a ζ = w g
          rw [w486531, dif_neg h1, dif_neg h2]; exact e1
        · show w486531 D w' δ a ζ = w' g
          rw [w486531, dif_neg w860464, dif_neg h2']; exact e2
  have w841737 : v208099 D w w' δ a ζ 200 fun v => v676901 D v δ a ζ := by
    by_cases h1 : ∃ q, w022940 D w δ (v157470 a ζ q)
    · have w860464 : ∃ q, w022940 D w' δ (v157470 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = w860464.choose := w704763 hR h1 w860464
      obtain ⟨g, hg, e1, e2⟩ := w901493 H hζ (hch h1.choose)
      refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
      · show v676901 D w δ a ζ = w g
        rw [v676901, dif_pos h1]; exact e1
      · show v676901 D w' δ a ζ = w' g
        rw [v676901, dif_pos w860464, ← hc]; exact e2
    · have w860464 : ¬ ∃ q, w022940 D w' δ (v157470 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (v157470 a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (v157470 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := w704763 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := w737814 H hζ (hch h2.choose)
        refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
        · show v676901 D w δ a ζ = w g
          rw [v676901, dif_neg h1, dif_pos h2]; exact e1
        · show v676901 D w' δ a ζ = w' g
          rw [v676901, dif_neg w860464, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (v157470 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := w737814 H hζ w533875
        refine ⟨g, w026877 (by norm_num) hg, ?_, ?_⟩
        · show v676901 D w δ a ζ = w g
          rw [v676901, dif_neg h1, dif_neg h2]; exact e1
        · show v676901 D w' δ a ζ = w' g
          rw [v676901, dif_neg w860464, dif_neg h2']; exact e2
  have hep : v208099 D w w' δ a ζ 200 fun v => f670928 D v a := w645148 (w840475 H hζ w533875) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, w752718 H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, w841737, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [w645148 (w501370 H hζ (hch q)) (by norm_num),
      w645148 (w432426 H hζ (hch q)) (by norm_num),
      w645148 (w802801 H hζ (hch q)) (by norm_num), w645148 (w497088 H hζ (hch q)) (by norm_num)]

end w439130.w376741
