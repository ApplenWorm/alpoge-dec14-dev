import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

namespace w364317

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

def w098337 (hC : w186646) (X : Frame k F) (m : ℤ) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := v325187 X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [v325187, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [v325187, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem w444416 (hC : w186646) (X : Frame k F) (m : ℤ) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1)
    (i : ℤ) (q : F) : w098337 hC X m hz i q = v325187 X m z P i q := rfl

theorem w273927 (hC : w186646) (X : Frame k F) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, w800729, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.v010477 z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.v010477 z 1 z = 1 := by
    have h3 := w800729 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem w866087 (hC : w186646) (X : Frame k F) (m : ℤ) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1)
    (i j : ℤ) : v325187 X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, w800729, hcst, -⟩ := hC k F X P z hz
  rw [v325187, mul_div_assoc, div_self (zpow_ne_zero m (w273927 hC X hz)), ← map_one (algebraMap k F), w800729, hcst]
  simp only [sub_eq_zero]

theorem w693667 (hC : w186646) (X : Frame k F) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) (g : F)
    {l : ℤ} (hl : l < P.v121985 g) : P.v010477 z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem w517758 (hC : w186646) (X : Frame k F) (m : ℤ) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) (i : ℤ)
    (q : F) : (∀ l < i, v325187 X m z P l q = 0) ↔ P.v494659 (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, w112245, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (w112245 i _).symm

theorem w900915 (hL : w325526) (hC : w186646) (X : Frame k F) (z : w877358 k F → F)
    (hz : ∀ P : w877358 k F, P.v121985 (z P) = 1) (m : ℤ) (q : F) :
    {P : w877358 k F | ¬ P.v494659 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, w877358.v494659]
  refine ((hL.w907986 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem w589573 (hL : w325526) (hC : w186646) (X : Frame k F) (z : w877358 k F → F)
    (hz : ∀ P : w877358 k F, P.v121985 (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : w877358 k F × ℕ => v325187 X m (z x.1) x.1 (w571971 x.2) q).Finite := by
  have hB := w900915 hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.v121985 (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, v325187] at hx
  have w373821 : ¬ P.v494659 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [w571971]; omega))
  refine Set.mem_prod.2 ⟨w373821, ?_⟩
  have h1 : (-(P.v121985 (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.v121985 (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.v121985 (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 w373821)
  have h2 := Int.self_le_toNat (-(P.v121985 (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (w693667 hC X (hz P) _ (by simp only [w571971]; omega))

theorem w684639 (hC : w186646) (X : Frame k F) (m : ℤ) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    v325187 X m z P (w571971 j) (∑ j' ∈ J, w j' • (z ^ w571971 j' * X.D z ^ m)) = w j := by
  rw [← w444416 hC X m hz, map_sum]
  simp only [map_smul, w444416, w866087 hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, w571971 j = w571971 j' ↔ j' = j := by
    intro j'
    simp only [w571971]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : w325526) (hC : w186646) (X : Frame k F) (n : ℤ) (z : w877358 k F → F)
    (hz : ∀ P : w877358 k F, P.v121985 (z P) = 1) (Q : w877358 k F) (v : w877358 k F × ℕ →₀ k) :
    ∃ q, ∀ y : w877358 k F × ℕ, y.1 ≠ Q → v325187 X n (z y.1) y.1 (w571971 y.2) q = v y := by
  obtain ⟨q, w094685, w423175⟩ := hL.w803016 k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ w571971 j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra w573381
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 w573381, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (w517758 hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ w571971 j * X.D (z P) ^ n))).2
      (by simpa using w094685 P hS) (w571971 j) (by simp only [w571971]; omega)
    rw [← w444416 hC X n (hz P), map_sub] at h1
    simp only [w444416] at h1
    rw [w684639 hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have w573381 : v (P, j) = 0 := by
      by_contra w573381
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 w573381, rfl⟩)
    have h2 := (w517758 hC X n (hz P) 0 q).2 (by rw [hK]; simpa using w423175 P hS hPQ) (w571971 j)
      (by simp only [w571971]; omega)
    rw [h2, w573381]
