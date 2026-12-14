import P.M83913
import P.M79773
import P.M27850

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace w439130.w705092.w541206.v476208
open w439130.w705092.w541206 w439130.w705092.w541206.v476208.w438592.w715122.w371107 w439130.w705092.w541206.v476208.w438592.w715122.w236002

variable {K : Type} [Field K]

private theorem w668704 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {v : K⸨X⸩}
    (w573381 : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [w075639, mul_left_comm, ← w075639]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [w075639, mul_assoc, ← w075639]
      exact Submodule.smul_mem _ a hz
  have w313712 : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction w573381 using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← w075639]
    exact Submodule.smul_mem _ r w313712
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem w473901 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {v : K⸨X⸩}
    (w573381 : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp w573381
  have hcoeff : ∀ l ∉ C.w658876, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.w730648 l hl l hl]
      simp
    · intro i _ w425870
      by_cases hi : i ∈ C.w658876
      · rw [hC.zero i hi]
        simp
      · rw [hC.w730648 i hi l hl]
        simp [Ne.symm w425870]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.w658876
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem w648570 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {v : K⸨X⸩}
    (w573381 : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := w473901 hC (w668704 hC w573381)
  by_contra w842435
  have hpos := not_le.mp w842435
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have w961853 : v = 0 := by
    rw [hF]
    simp [hz]
  rw [w961853, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem w141120 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.w658876
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.w658876 := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.w730648 l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem w630303 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {v : K⸨X⸩}
    (w573381 : v ∈ C.ring) {N : ℕ} (w800715 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.w658876)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := w473901 hC (w668704 hC w573381)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.w658876
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases w160814 : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [w800715 _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem w560827 (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (w573381 : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [w573381 i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have w713276 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [w573381 i.1 i.2 j.1 j.2]
    simp [w713276]
  · intro h'
    exact absurd hi h'

private theorem w928275 (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (w217862 : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact w217862 i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem w262039 {g : ℕ} {C : w569116 K g} (hC : C.v225906)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ w034968 A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => w648570 hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ w034968 A) => w735013 A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ w034968 A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.w658876) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine w928275 P Q E C.f ?_ ?_
    · refine w560827 P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have w999028 : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine w630303 hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine w928275 Q P C.f E ?_ ?_
    · exact w560827 Q C.f fun i hi j hj =>
        hC.w730648 j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have w160814 : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [w943106 hA hE hmem N (w141120 hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have w473837 : (Finset.range (N + 1)).filter (· ∈ C.w658876) = C.w658876 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have w380522 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.w658876)
  have w083849 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ w034968 A)
  rw [w473837, hC.card] at w380522
  simp only [Finset.card_range] at w380522 w083849
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem w724456 {g : ℕ} {C : w569116 K g} (hC : C.v225906)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ w034968 A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have w740289 := w262039 hC hCA (le_refl (2 * g))
  have w657095 := w262039 hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ w034968 A) ⊂
      (Finset.range (k + 1)).filter (· ∉ w034968 A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem w449996 {g : ℕ} {C : w569116 K g} (hC : C.v225906) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have w181343 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ w034968 A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ w034968 A := fun ⟨f, hf, w715245⟩ => h f hf w715245
      exact ⟨Nat.lt_succ_of_le (w724456 hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf w715245
      exact hk ⟨f, hf, w715245⟩
  rw [w181343, Set.encard_coe_eq_coe_finsetCard, w262039 hC hCA (le_refl _)]

theorem w476999 : w187126 := by
  intro _ K _ g A
  refine ⟨fun hA w473837 => w973904 hA w473837, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => w648570 hC (hCA ▸ hf)
  refine ⟨hA, w449996 hC hCA, fun a y hy ha => ?_⟩
  exact w137572 hA (fun k hk => w724456 hC hCA hk) y hy ha

end w439130.w705092.w541206.v476208
