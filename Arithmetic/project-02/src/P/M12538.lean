import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical
open Polynomial

section w569116

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w091413 (hM : w458836) (hR : w420554) (P : w877358 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.v121985 a := by
  by_contra h
  have h0 : 0 ≤ P.v121985 a := by
    unfold w877358.v121985
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.v121985 a⁻¹ = 0 := by rw [P.w926864 hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem w778723 (hM : w458836) (hR : w420554) (P : w877358 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.w600707 a := by
  have w713276 : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := w091413 hM hR P ha ha0 hm
    have h2 : P.w600707 a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold w877358.v121985 at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem w713276 hbdd
  exact h

private theorem w877358.w237611 (hM : w458836) (hA : w290944) (hR : w420554) (P : w877358 k F) :
    ∃ π : F, P.v121985 π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.v121985 a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := w091413 hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.v121985 x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, w437290, w110546⟩ := Nat.find_spec hex
  have w469865 : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [w437290]; omega) (hno a)
    · exact h
  have w159613 : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.v494659 (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := w091413 hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have w350021 : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have w158765 : (⟨a, w350021⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := w778723 hM hR P w350021 ha0
    have hn : P.w600707 a = Nat.find hex := by
      have : P.v121985 a = P.w600707 a := by unfold w877358.v121985; simp only [w350021, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right w469865 h
  rw [pow_two] at w158765
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.v494659 (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.w058150 hM (w159613 x hx) (w159613 y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ w158765 with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem w105156 (hM : w458836) (hA : w290944) (P : w877358 k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.v121985 a = r) (hb : P.v494659 (r + 1) b) : ¬P.v494659 (r + 1) (a + b) := by
  intro h
  have h' : P.v494659 (r + 1) (a + b - b) := P.w305260 hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end w569116

private theorem w695987 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (w036682 : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key w036682
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]

variable (F) in
private abbrev w568910 (S : Finset (w877358 k E)) : Type := Σ Q : S, Fin (Q.1.w444202 F)

private theorem w049847 (w298347 : w898008) {P : w877358 k F} {Q : w877358 k E} (hQ : Q.v746011 F = P)
    {n : ℤ} {d : F} (hd : P.v494659 n d) : Q.v494659 (Q.w444202 F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases w579870 : d = 0
  · exact Or.inl (by simp [w579870])
  right
  rw [w298347 k F E Q d w579870, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [w030724 k F] in
private theorem w781562 (hM : w458836) (hA : w290944) (hR : w420554) (hW : w014210)
    (S : Finset (w877358 k E)) :
    ∃ w : w568910 F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i) := by
  have h : ∀ i : w568910 F S, ∃ g : E, g ≠ 0 ∧ i.1.1.v121985 g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) g := by
    rintro ⟨⟨Q, w403273⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.w237611 hM hA hR
    have w452736 : π ≠ 0 := by
      intro h
      rw [h, Q.v511322] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.w444202 F : ℤ))
    have w298011 := hg Q w403273
    simp only [↓reduceIte] at w298011
    have w472461 : Q.v121985 (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.v182947 hM w452736, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := w105156 hM hA Q (pow_ne_zero _ w452736) w472461 w298011
    rw [← hsplit] at hnot
    have w112245 : Q.v494659 (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr w472461.ge) (Q.w826404 (by omega) w298011)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases w112245 with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.v121985 g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' w713276
      have := hg Q' hQ'
      simp only [w713276, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : w877358 k F} {S : Finset (w877358 k E)} {w : w568910 F S → E}

omit [w030724 k F] in
private theorem w686164 (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i)) (i : w568910 F S) (Q : w877358 k E)
    (hQ : Q ∈ S) : Q.v494659 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.w826404 (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [w030724 k F] in
private theorem w950503 (hM : w458836) (hA : w290944) (hC : w620385)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i))
    (c : w568910 F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.w444202 F)
    (h : Q.1.v494659 m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.w444202 F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.w444202 F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, w621878, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with w910356
  set i0 : w568910 F S := ⟨Q, ⟨n, hnlt⟩⟩ with w802658
  have w220781 : Q.1.v494659 ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.w479887 hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have w713276 : (j' : ℕ) ≠ n := fun h => hii (by rw [w802658, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.w107207 hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have w112245 := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.w058150 hM (Q.1.w133803 hC (c ⟨Q', j'⟩)) w112245
      rw [zero_add] at this
      exact Q.1.w826404 (by omega) this
  have hlead : Q.1.v121985 (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.w107207 hM hC w621878, (hw i0).2.1]
  have w446516 : Q.1.v494659 ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.w826404 (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at w446516
  exact w105156 hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 w621878) (hw i0).1) hlead w220781 w446516

private theorem w529620 (w298347 : w898008) (hV : w424825) (hM : w458836) (hA : w290944)
    (hC : w620385) (hS : ∀ Q, Q.v746011 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i))
    (b : w568910 F S → F) (hb : ∀ i, P.v494659 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.w444202 F)
    (h : Q.1.v494659 m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.w444202 F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine w950503 hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.w305260 hM hA h (Q.1.w826404 (by omega : (m : ℤ) ≤ Q.1.w444202 F)
    (Q.1.w479887 hA _ _ _ fun i _ => ?_))
  have h1 := w049847 w298347 ((hS Q.1).2 Q.2) (P.w086193 hV (hb i))
  have h2 := w686164 hw i Q.1 Q.2
  have := Q.1.w058150 hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem w361853 (w298347 : w898008) (hV : w424825) (hM : w458836) (hA : w290944)
    (hC : w620385) (hS : ∀ Q, Q.v746011 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i))
    {z : F} (hz : P.v121985 z = 1) (a : w568910 F S → F)
    (ha : ∀ Q ∈ S, Q.v494659 0 (∑ i, algebraMap F E (a i) * w i)) (i : w568910 F S) :
    P.v494659 0 (a i) := by
  by_contra hneg
  let g : w568910 F S → ℤ := fun i => if a i = 0 then 0 else P.v121985 (a i)
  obtain ⟨i0, -, w802658⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (w802658 i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have w934268 : g i0 = P.v121985 (a i0) := by simp only [g, ha0, ↓reduceIte]
  have w333658 : z ≠ 0 := by
    intro h
    rw [h, P.v511322] at hz
    omega
  set N := (-(g i0)).toNat with w204067
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : w568910 F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.v494659 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ w333658) h, P.v182947 hM w333658, hz]
      have := w802658 i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.v494659 (Q.w444202 F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have w830813 : P.v494659 (N : ℤ) (z ^ N) := Or.inr (by rw [P.v182947 hM w333658, hz, mul_one])
    have h1 := w049847 w298347 ((hS Q).2 hQ) w830813
    have := Q.w058150 hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.w826404 ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.w444202 F)]
  have w107972 : P.val (b i0) = 0 :=
    w529620 w298347 hV hM hA hC hS hw b hb i0.1 (i0.1.1.w444202 F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.v494659 1 (b i0) := by
    have := P.w086193 hV (hb i0)
    rwa [w107972, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ w333658] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ w333658) ha0, P.v182947 hM w333658, hz] at h
    omega

private theorem w508910 (w298347 : w898008) (hV : w424825) (hM : w458836)
    (hA : w290944) (hC : w620385) (hS : ∀ Q, Q.v746011 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i))
    {z : F} (hz : P.v121985 z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra w713276
  have w333658 : z ≠ 0 := by
    intro h
    rw [h, P.v511322] at hz
    omega
  let a : w568910 F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.v494659 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := w361853 w298347 hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero w333658 h
  · rw [P.w926864 hM w333658, hz] at h
    omega

private theorem w725243 (w298347 : w898008) (hV : w424825) (hM : w458836) (hA : w290944)
    (hC : w620385) (hR : w420554) (hS : ∀ Q, Q.v746011 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.v121985 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.v494659 (Q.w444202 F) (w i))
    {z : F} (hz : P.v121985 z = 1) (B : Module.Basis (w568910 F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.v494659 0 f) :
    (∀ i, P.v494659 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.w444202 F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with w948971
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.v494659 0 (A i j) := by
    intro i j
    refine w361853 w298347 hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.w058150 hM (hf Q hQ) (w686164 hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (w568910 F S) (w568910 F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have w732227 : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.w154774 hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.v939105 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.w154774 hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.v854966 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← w732227, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have w795580 : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (w568910 F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (w568910 F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : w568910 F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine w529620 w298347 hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.w444202 F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.w058150 hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have w150941 : ∀ (Q : S) (l j : Fin (Q.1.w444202 F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : w568910 F S := ⟨Q, l⟩
    let b : w568910 F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.v494659 0 (b r) := fun r => by
      refine P.w305260 hM hA (hAint r i) ?_
      split_ifs
      · exact P.w133803 hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have w112245 : Q.1.v494659 ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.w086193 hV (hf Q.1 Q.2)
      have h2 : Q.1.v494659 ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.w058150 hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := w529620 w298347 hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 w112245 j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have w800715 : ∀ (Q : S) (l j : Fin (Q.1.w444202 F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := w150941 Q l j hjl.le
    have w713276 : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [w713276] using this
  have hdiag : ∀ i : w568910 F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := w150941 Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.v854966 hM hA hC hV (P.w305260 hM hA (hAint _ _) (P.w133803 hC _))
      (P.w133803 hC _), h0, P.w154774 hM hA hC hV, zero_add]
  let key : w568910 F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have w036682 : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have w631905 : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply w800715
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, w695987 _ key w036682 w631905]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.w444202 F)

end Ext

theorem w628274 : w786684 := by
  intro hSR w298347 _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.w237611 hM hA hR
  obtain ⟨w, hw⟩ := w781562 (F := F) hM hA hR hW S
  have hli := w508910 w298347 hV hM hA hC hS hw hz
  have hcard : Fintype.card (w568910 F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.w444202 F)]
    exact hsum
  exact ⟨S, hS, w725243 w298347 hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end w439130.w902588
