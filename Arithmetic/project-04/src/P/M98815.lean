import Mathlib
import P.M20694
import P.M08580
import P.M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem w397447 (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem w987435 (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ w166291 G := by
  rw [w397447]
  exact natDegree_map_le

theorem w893705 {m : ℕ} {w131897 : L[X][X]} (h : w030724 m w131897) (y : L) :
    w131897.eval (Polynomial.C y) ≠ 0 := by
  rw [w397447]
  exact w041573 (w568666.mpr h) y

theorem w913657 {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (w795580 : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem w779567 {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, w166291 (M i j) ≤ d) : w166291 M.det ≤ k * d := by
  unfold w166291
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem w498587 {m1 w066881 : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, w166291 (F.coeff k) ≤ d) (hG : ∀ k, w166291 (G.coeff k) ≤ d) (i j : Fin (m1 + w066881)) :
    w166291 (sylvester F G m1 w066881 i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [w166291]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [w166291]

end C

theorem w978397 {m : ℕ} {w076585 w598221 : L[X][X]} (h1 : w030724 m w076585) (h2 : w030724 m w598221) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, v359527 w076585 w598221 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * w353116 w076585 w598221 x := by
  classical
  obtain ⟨F, w517647⟩ : ∃ F : L[X][X][X], F = w076585.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, w281082⟩ : ∃ G : L[X][X][X],
      G = w598221.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, w726349⟩ : ∃ R : L[X][X], R = resultant F G (w901615 w076585) (w901615 w598221) := ⟨_, rfl⟩
  obtain ⟨n, w955801⟩ : ∃ n : ℕ, n = w901615 w076585 * w166291 w598221 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have w304552 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := w955801 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, w166291 (F.coeff k) ≤ w166291 w076585 := by
    intro k
    rw [w517647, coeff_map]
    unfold w166291
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.w767609.mp le_rfl) k
  have hG : ∀ k, w166291 (G.coeff k) ≤ w166291 w076585 := by
    intro k
    rw [w281082, coeff_map, coe_mapRingHom]
    unfold w166291
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : w166291 R ≤ (w901615 w076585 + w901615 w598221) * w166291 w076585 := by
    rw [w726349]
    exact C.w779567 _ (C.w498587 F G _ hF hG)
  have hbound : (w901615 w076585 + w901615 w598221) * w166291 w076585 ≤ 2 * m ^ 2 := by
    calc (w901615 w076585 + w901615 w598221) * w166291 w076585 ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.w767609.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨w085608, w029106⟩ : ∃ w085608 : L[X], w085608 = v892529 w076585 x := ⟨_, rfl⟩
  have w806340 : w085608 ≠ 0 := w029106 ▸ C.w041573 h1 x
  obtain ⟨S1, w808527⟩ : ∃ S1 : Finset L, S1 = w715738 w076585 x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ w085608.eval y = 0 := fun y => by
    rw [w808527, w029106]
    unfold w715738
    rw [Multiset.mem_toFinset, mem_roots (w029106 ▸ w806340), IsRoot.def]
  have w568529 : S1.card = w901615 w076585 := w808527 ▸ hx1
  obtain ⟨-, w659182⟩ := C.w913657 w806340 hS1
    (by rw [w568529, w029106]; unfold v892529; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = v892529 (Bivariate.swap w598221) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.w041573 (C.w568666.mpr h2) y
  obtain ⟨w649985, w862787⟩ : ∃ w649985 : L → Finset L, ∀ y, w649985 y = w715738 (Bivariate.swap w598221) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ w649985 y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [w862787, hg]
    unfold w715738
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have w132578 : ∀ y ∈ S1, (w649985 y).card = w166291 w598221 := by
    intro y hy
    rw [w862787]
    exact hx2 y (w808527 ▸ hy)
  have w196808 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ w649985 y, (X - Polynomial.C a) := fun y hy =>
    (C.w913657 (hgne y) (hS2 y)
      (by rw [w132578 y hy, hg]; unfold v892529; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = w085608.map Polynomial.C := by
    rw [w517647, w029106]
    unfold v892529
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = w598221 := by
    rw [w281082, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have w402477 : R.map (evalRingHom x) = resultant (w085608.map Polynomial.C) w598221 (w901615 w076585) (w901615 w598221) := by
    have h := resultant_map_map F G (w901615 w076585) (w901615 w598221) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, w726349]
  have w301131 : w085608.map Polynomial.C = Polynomial.C (Polynomial.C w085608.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [w659182]
    simp [Polynomial.map_prod]
  have w221159 : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = w901615 w076585 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, w568529]
  have w855972 : R.map (evalRingHom x) =
      Polynomial.C (w085608.leadingCoeff ^ w901615 w598221) * ∏ a ∈ S1, g a := by
    rw [w402477, w301131, resultant_C_mul_left]
    conv_lhs => rw [← w221159]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) w598221 (w901615 w598221)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := w598221) (n := w901615 w598221) (r := Polynomial.C a) le_rfl, hg,
      C.w397447]
    rfl
  obtain ⟨T, w954161⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion w649985).filter (fun p => p.2 ∈ w649985 p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ w649985 p.1 := by
    intro p
    rw [w954161, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨w860464, _⟩, h2'⟩
      exact ⟨w860464, h2'⟩
    · rintro ⟨w860464, h2'⟩
      exact ⟨⟨w860464, Finset.mem_biUnion.2 ⟨_, w860464, h2'⟩⟩, h2'⟩
  obtain ⟨c, w839225⟩ : ∃ c : L, c = w085608.leadingCoeff ^ w901615 w598221 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have w076920 : c ≠ 0 := by
    rw [w839225]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 w806340))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [w855972, Finset.prod_congr rfl w196808, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 w649985 hT (f := fun p => X - Polynomial.C p.2), w839225,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 w649985 hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl w132578, Finset.sum_const, smul_eq_mul, w568529, w955801]
  have w295639 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have w795580 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have w639332 : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [w639332, hres, coeff_C_mul, ← w795580, w295639.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [w639332, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), w795580]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ w715738 w076585 x, ∑ x' ∈ w715738 (Bivariate.swap w598221) y, x' := by
    rw [Finset.sum_finset_product T S1 w649985 hT, w808527]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [w862787]
  refine ⟨by rw [hQx]; exact w076920, ?_⟩
  rw [w353116, ← hsum, ← w955801]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end w018216
