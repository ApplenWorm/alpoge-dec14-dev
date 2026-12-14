import P.M83913
import P.M81413
import P.M61021
import P.M42369
import P.M92878

noncomputable section

open scoped LaurentSeries


namespace w439130.w705092.w541206.w578785

open v476208 w419262 w493200

variable {L : Type} [Field L] {g : ℕ}

def w247385 (C : w569116 L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem w215922 (C : w569116 L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨w796543 C t, w191761 t⟩ : C.ring) = w247385 C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • w247385 C j := by
  apply Subtype.ext
  simp only [w796543, w247385, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w541206.w075639]
  exact (Algebra.smul_def _ _).symm

theorem w835596 (C : w569116 L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨w252617 C u, w614830 u⟩ : C.ring) = w247385 C (4 * g) + ∑ j, ((u j : ℕ) : L) • w247385 C j := by
  apply Subtype.ext
  simp only [w252617, w247385, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w541206.w075639]
  exact (Algebra.smul_def _ _).symm

theorem w066469 {C : w569116 L g} (hC : C.v225906) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      w247385 C j - algebraMap L C.ring (χ (w247385 C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := w882896.w816360 hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := w882896.w816360 hC ▸ hx1
    have hyr : y ∈ C.ring := w882896.w816360 hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := w882896.w816360 hC ▸ hx1
    have hyr : y ∈ C.ring := w882896.w816360 hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem w761566 {C : w569116 L g} (hC : C.v225906) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (w247385 C j) = χ (w247385 C j)) : χ' = χ := by
  ext x
  have hx := w066469 hC χ x
  have w441061 : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      w247385 C j - algebraMap L C.ring (χ (w247385 C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := w441061 hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem w340594 {C : w569116 L g} (hC : C.v225906) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      w247385 C j - algebraMap L C.ring (χ (w247385 C j))) := by
  intro x hx
  have := w066469 hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem w250352 {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem w151107 {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := w250352 χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem w341822 {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : w371391 a y) (r : L) :
    w371391 a (y - algebraMap L L⸨X⸩ r) := by
  rw [w541206.w752861]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem w068392 {a : ℕ} {y : L⸨X⸩} (hy : w371391 a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have w713276 : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨w713276, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact w713276 (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem w846034 [IsAlgClosed L] (hSR : w157996)
    (w833363 : v911848) {C : w569116 L g} (hC : C.v225906) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (w469849 : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, w707149 (4 * g + 1) (4 * g) (w796543 C t) (w252617 C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨w796543 C t, w191761 t⟩, χ ⟨w252617 C u, w614830 u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (w833363 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨w796543 C t, w191761 t⟩ ⟨w252617 C u, w614830 u⟩
    (F t u) hC (by omega) (by omega) hcop (w919705 hC t) (w618002 hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro w140992 χ
  obtain ⟨y₀, hy₀, w441061⟩ := h1.1 w140992 χ
  set e : ℕ → C.ring := fun j => w247385 C j - algebraMap L C.ring (χ (w247385 C j)) with w878028
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => w250352 χ hy₀ w441061 (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! w264725
    apply h2 χ
    refine (w340594 hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [w264725 j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := w421151 (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro w573381
        exact hcj (congrFun w573381 ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with w921635
  set y : C.ring := ⟨w796543 C t, w191761 t⟩ with w964859
  set w := y - algebraMap L C.ring (χ y) with w032782
  have w107972 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (w247385 C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (w247385 C j) := by
    intro χ'
    rw [w964859, w215922, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [w032782, w107972 χ, w964859, w215922]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, w921635, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have w237809 := w151107 χ hy₀ w441061 hk hw
  obtain ⟨hw1, w503105⟩ := w068392
    (w341822 (by omega) (w919705 hC t) (χ y))
  have w281603 : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w w281603 w503105
  have w049830 : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := w049830.toFinset.erase χ with w333378
  have hs : s.card ≤ N := by
    have h4 : w049830.toFinset.card ≤ 4 * g + 1 := by
      rw [w049830.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ w049830.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have w559861 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [w032782, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have w317972 : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨w252617 C u, w614830 u⟩ = χ' (w247385 C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (w247385 C j) := by
    intro u χ'
    rw [w835596, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (w247385 C j) - χ (w247385 C j) with w760176
  obtain ⟨u, hu⟩ := w421151 hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! w579418
    obtain ⟨h4, w573381⟩ := w579418
    obtain ⟨w713276, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, w559861, sub_eq_zero] at hmem
    apply w713276
    have w800715 : ∀ j ≤ 4 * g, χ' (w247385 C j) = χ (w247385 C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun w573381 ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply w761566 hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact w800715 j (by omega)
    · rw [w107972 χ', w107972 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (w247385 C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (w247385 C j) :=
        Finset.sum_congr rfl fun j _ => by rw [w800715 j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨w252617 C u, w614830 u⟩ = χ ⟨w252617 C u, w614830 u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra w713276
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨w713276, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, w559861, hy', sub_self]⟩
    apply hu χ' hmem
    rw [w317972 u χ', w317972 u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (w247385 C j) - χ (w247385 C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (w247385 C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (w247385 C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (w247385 C (4 * g)) - χ (w247385 C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (w247385 C j) - χ (w247385 C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, w237809⟩⟩

end w439130.w705092.w541206.w578785
