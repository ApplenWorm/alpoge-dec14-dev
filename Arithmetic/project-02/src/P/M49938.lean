module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828 MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)
open w439130.V.w121505.w997786
open Fintype (card)

namespace w864908

section Norm
variable {σ : Type}

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  unfold w526300
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg]

theorem w669383 (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [w526300, support_X, coeff_X]

theorem w912487 (i j : σ) : w526300 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [w526300, support_monomial, coeff_monomial]

theorem w424159 {κ : Type} [Fintype κ] :
    w526300 (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [w526300]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (w187810 _ _).trans (by rw [w669383]; omega)

theorem w069828 {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : w526300 P ≤ a + 2) : v721114 X (size M) P := by
  refine ⟨hd.trans (w366709 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section w799124
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem w594278 {M' k k' : ℕ} (h : 𝒢.w131981 a X M k) (ha : a ≤ M')
    (hle : M' + w353121 a k' ≤ M + w353121 a k) :
    𝒢.w131981 a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (w666759 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (w666759 hle))⟩⟩

variable (hR : w311652)
include hR

theorem w919850 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X M f) (hg : 𝒢.w799124 X M g) : 𝒢.w799124 X (M + w353121 a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (w069828 hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [w912487]; omega))
  simpa using h

theorem w708941 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X M f) (hg : 𝒢.w799124 X M g) : 𝒢.w799124 X (M + w353121 a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (w069828 hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (w187810 _ _).trans ?_
          rw [w423254, w669383, w669383]
          omega))
  simpa using h

theorem w888360 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.w799124 X M (t i)) : 𝒢.w799124 X (M + w353121 a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (w069828 hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (w424159.trans (by omega)))
  simpa using h

theorem w762679 {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.w131981 a X M 2) (hf : 𝒢.w799124 X M f)
    (hd : ∀ i, 𝒢.w799124 X M (d (𝒢.T i))) : 𝒢.w799124 X (M + w353121 a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem w781289 {f : 𝒢.K} (hr : 𝒢.w131981 a X M 0) (hf : 𝒢.w799124 X M f) : 𝒢.w799124 X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem v422543 {f : 𝒢.K} (hr : 𝒢.w131981 a X M 0) (hf : 𝒢.w799124 X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end w799124


section Values
variable {𝒢 : Germ ℚ}

theorem w557432 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

theorem v854966 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [w557432 h, w557432 h', w557432 (add_mem h h'), ← map_add]; rfl

theorem v939105 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [w557432 h, w557432 h', w557432 (mul_mem h h'), ← map_mul]; rfl

theorem v701206 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [w557432 h, w557432 h', w557432 (sub_mem h h'), ← map_sub]; rfl

theorem v767216 : 𝒢.z.val 0 = 0 := by
  rw [w557432 (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem v511997 : 𝒢.z.val 1 = 1 := by
  rw [w557432 (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem v082918 {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [v767216]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [v854966 (h i) ih.1, ih.2]⟩

theorem v122144 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, v767216]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← v939105 h h', mul_inv_cancel₀ hy, v511997]

theorem w719015 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (w573381 : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h w573381

theorem w014591 (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [w557432 (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem w714218 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, w867565⟩ := w014591 (𝒢 := 𝒢) q.num
  obtain ⟨hd, w672845⟩ := w014591 (𝒢 := 𝒢) q.den
  have w579870 : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [w672845]; exact_mod_cast q.den_ne_zero
  have hi := w719015 hd w579870
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [v939105 hn hi, v122144 hd hi, w867565, w672845]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem w659562 (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := w714218 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [v939105 hq h, hqv]⟩

theorem w852433 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem w168609 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [w852433]
  obtain ⟨h1, h2⟩ := v082918 (𝒢 := 𝒢) Finset.univ fun j => (w659562 (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (w659562 (e j) (h j)).2⟩

theorem w722807 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let w961900 : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix w961900 := by ext i j; rfl
  have w557112 : M.det = 𝒢.z.A.subtype w961900.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype w961900.det ∈ 𝒢.z.A := w961900.det.2
  rw [w557112, w557432 hmem, show (⟨𝒢.z.A.subtype w961900.det, hmem⟩ : 𝒢.z.A) = w961900.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [w961900, w557432 (h i j)]

end Values

section w738162
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def w535166 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := w563317 f g
  map_add' d e := by
    simp only [w563317, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [w563317, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w658649 (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem w640796 (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    w563317 f g (q • d) = (q : K) * w563317 f g d := by
  rw [w658649]; exact (w535166 f g).map_smul _ _

theorem w631214 (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    w563317 f g (∑ j ∈ s, d j) = ∑ j ∈ s, w563317 f g (d j) := map_sum (w535166 f g) d s

theorem w959428 (f g : ι → K) (d : Derivation ℚ K K) : w563317 f g (-d) = -w563317 f g d :=
  map_neg (w535166 f g) d

theorem w833404 (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    w563317 f (fun i => g i / c) d = c⁻¹ * w563317 f g d := by
  simp only [w563317, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w157634 {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, w563317 f g (b x) = w563317 f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    w563317 f g d = w563317 f' g' d :=
  LinearMap.eqOn_span (f := w535166 f g) (g := w535166 f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end w738162

section w445056
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem w387739 (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (w563317 F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : w563317 F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [w563317, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (v082918 Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v939105 (hG i) (hm i), v939105 (hd i) (hF' i), v122144 (hF i) (hF' i), div_eq_mul_inv]

theorem w551734 (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (w111912 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (w739744 : ∀ i, h (G i) ∈ 𝒢.z.A) (w498977 : ∀ i, v (F i) ∈ 𝒢.z.A) (w152601 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    w893584 F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (w893584 F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : w893584 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [w893584, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (w739744 i) (mul_mem (w498977 i) (hF' i))) (mul_mem (w111912 i) (mul_mem (w152601 i) (hF' i)))
  obtain ⟨h1, h2⟩ := v082918 Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [v701206 (mul_mem (w739744 i) (mul_mem (w498977 i) (hF' i)))
      (mul_mem (w111912 i) (mul_mem (w152601 i) (hF' i))),
    v939105 (w739744 i) (mul_mem (w498977 i) (hF' i)), v939105 (w111912 i) (mul_mem (w152601 i) (hF' i)),
    v939105 (w498977 i) (hF' i), v939105 (w152601 i) (hF' i), v122144 (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : w311652)
include hR

theorem w653183 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.w131981 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.w799124 X M (F i)) (hG : ∀ i, 𝒢.w799124 X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (w573381 : ∀ j, 𝒢.w799124 X M (v (𝒢.T j))) :
    𝒢.w799124 X (M + w353121 a 2 + 4 * w353121 a 1) (w563317 F G v) := by
  have hr0 : 𝒢.w131981 a X M 0 :=
    w594278 hr haM (by have := w220571 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ w353121 a 2 := w859535 a 2
  have w498977 : ∀ i, 𝒢.w799124 X (M + w353121 a 2) (v (F i)) := fun i => w762679 hR hr (hF i) w573381
  have hFi : ∀ i, 𝒢.w799124 X (M + w353121 a 2) (F i)⁻¹ := fun i =>
    w781718 (by omega) le_rfl (by omega) (w781289 hR hr0 (hF i))
  have ht : ∀ i, 𝒢.w799124 X (M + w353121 a 2 + w353121 a 1 + w353121 a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    w919850 hR hs (by omega) hX ha (w781718 (by omega) le_rfl (by omega) (hG i))
      (w919850 hR hs (by omega) hX ha (w498977 i) (hFi i))
  have hsum := w888360 hR hs (by omega) hX hκ ht
  have he : w563317 F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [w563317, div_eq_mul_inv]
  rw [he]
  exact w781718 (by omega) le_rfl (by omega) hsum

theorem w932621 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.w131981 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.w799124 X M (F i)) (hG : ∀ i, 𝒢.w799124 X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (w573381 : ∀ j, 𝒢.w799124 X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.w799124 X M (h (𝒢.T j))) :
    𝒢.w799124 X (M + w353121 a 2 + 4 * w353121 a 1) (w893584 F G v h) := by
  have hr0 : 𝒢.w131981 a X M 0 :=
    w594278 hr haM (by have := w220571 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ w353121 a 2 := w859535 a 2
  have hFi : ∀ i, 𝒢.w799124 X (M + w353121 a 2) (F i)⁻¹ := fun i =>
    w781718 (by omega) le_rfl (by omega) (w781289 hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.w799124 X M (d (𝒢.T j))) →
      (∀ j, 𝒢.w799124 X M (e (𝒢.T j))) →
      ∀ i, 𝒢.w799124 X (M + w353121 a 2 + w353121 a 1 + w353121 a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => w919850 hR hs (by omega) hX ha
      (w781718 (by omega) le_rfl (by omega) (w762679 hR hr (hG i) hd))
      (w919850 hR hs (by omega) hX ha (w762679 hR hr (hF i) he) (hFi i))
  have ht := fun i => w708941 hR hs (by omega) hX ha (hq h v hh w573381 i) (hq v h w573381 hh i)
  have hsum := w888360 hR hs (by omega) hX hκ ht
  have he : w893584 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [w893584, div_eq_mul_inv]
  rw [he]
  exact w781718 (by omega) le_rfl (by omega) hsum

end w445056

theorem w541522 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem w743314 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem w638336 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (w062432 : ∀ a x, w563317 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (w144888 w307732 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    w563317 f g ⁅∑ x, Sum.elim w144888 y x • b (.inl x), ∑ x, Sum.elim w307732 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * w563317 f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have w301260 : ∀ i a, w563317 f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, w959428, w062432, neg_zero]
  have w660186 : ∀ d : Derivation ℚ K K, w563317 f g ⁅d, ∑ x, Sum.elim w307732 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim w307732 y' x : ℚ) : K) * w563317 f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, w631214]
    exact Finset.sum_congr rfl fun x _ => by rw [w743314, w640796]
  rw [sum_lie, w631214, Fintype.sum_sum_type]
  have h1 : ∀ a, w563317 f g
      ⁅Sum.elim w144888 y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim w307732 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [w541522, w640796, w660186, Finset.sum_eq_zero fun x _ => by rw [w062432, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w541522, w640796, w660186, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [w301260, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem w764538 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : w950587 x V U G) (hle : G' ≤ G) :
    w950587 x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem w740882 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem w632637 {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := w659562 (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end w864908
end w439130.V.w121505
