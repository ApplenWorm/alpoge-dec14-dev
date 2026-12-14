module
public import P.M89751
import P.M81379
import P.M91104

@[expose] public section

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V w439130.V.w618655 w439130.w534333 w439130.w056610.w637777

namespace w221525

theorem w814784 {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w002415 {σ : Type} (e : ℕ) : v992012 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := w439130.w966260.w930355.w775602 (σ := σ)
  unfold w439130.w966260.w930355.w526300 at h
  rw [h]
  exact Nat.one_le_two_pow

theorem w248387 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 e P)
    (hQ : v992012 e' Q) : v992012 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := w439130.w966260.w930355.w748342 P Q
  unfold w439130.w966260.w930355.w526300 at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

theorem w266155 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 e P) (k : ℕ) :
    v992012 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := w439130.w966260.w930355.w473754 P k
  unfold w439130.w966260.w930355.w526300 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

theorem w611022 {σ : Type} {e f m : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 e P) (hm : m ≤ 2 ^ f) :
    v992012 (f + e) (m • P) := by
  classical
  refine ⟨(totalDegree_smul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), ?_⟩
  have h₁ : ∑ u ∈ (m • P).support, ((m • P).coeff u).natAbs =
      ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs :=
    Finset.sum_congr rfl fun u _ => by
      rw [coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h₁]
  calc ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs
      ≤ ∑ u ∈ P.support, m * (P.coeff u).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_smul fun _ _ _ => Nat.zero_le _
    _ = m * ∑ u ∈ P.support, (P.coeff u).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ f * 2 ^ e := Nat.mul_le_mul hm hP.2
    _ = 2 ^ (f + e) := (pow_add 2 f e).symm

theorem w284832 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : v992012 g H) (k : ℕ) : v992012 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

theorem w468602 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem w847821 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem w322671 {σ : Type} {h : ℕ} {P : Polynomial (MvPolynomial σ ℤ)}
    (w795580 : P.natDegree ≤ h) (hP : ∀ k, v992012 h (P.coeff k)) (j k : ℕ) :
    v992012 (h * h + h) ((Polynomial.derivative^[j] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k + j ≤ h
  · refine w611022 (hP _) ?_
    calc (k + j).descFactorial j ≤ (k + j) ^ j := Nat.descFactorial_le_pow _ _
      _ ≤ (2 ^ h) ^ j := Nat.pow_le_pow_left (hk.trans Nat.lt_two_pow_self.le) _
      _ = 2 ^ (h * j) := (pow_mul 2 h j).symm
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    exact ⟨by simp, by simp⟩

theorem w699760 {R K : Type} [CommRing R] [Field K] [CharZero K] (f : R →+* K)
    {Q : Polynomial R} (hd : 1 ≤ Q.natDegree) (hl : f Q.leadingCoeff ≠ 0) {x : K}
    (hx : Q.derivative.eval₂ f x ≠ 0) :
    Q.integralNormalization.derivative.eval₂ f (f Q.leadingCoeff * x) ≠ 0 := by
  set c := f Q.leadingCoeff
  have key : (Q.integralNormalization.map f).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ (Q.natDegree - 1)) * Q.map f := by
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd f r
  have w197245 := congrArg (fun p => (Polynomial.derivative p).eval x) key
  simp only [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_mul, zero_add, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.derivative_map, Polynomial.eval_map] at w197245
  intro h0
  rw [h0, mul_zero] at w197245
  exact mul_ne_zero (pow_ne_zero _ hl) hx w197245.symm

theorem w630949 {K A : Type} [Field K] [CharZero K] [Field A] {s : ℕ} {w : Fin s → K}
    (hw : gen w = ⊤) {φ ψ : K →+* A} (h : ∀ l, φ (w l) = ψ (w l)) : φ = ψ := by
  ext x
  have hx : x ∈ gen w := hw ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap q => rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem w313299 {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (A : Type) [Field A]
    [Algebra F A] [Fintype (K →ₐ[F] A)] {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (g : ℕ)
    (Q : Fin s → Polynomial A) (w307765 : ∀ l, Q l ≠ 0) (w308868 : ∀ l, (Q l).natDegree ≤ g)
    (w432456 : ∀ (φ : K →ₐ[F] A) l, (Q l).IsRoot (φ (w l))) : Fintype.card (K →ₐ[F] A) ≤ g ^ s := by
  classical
  have hinj : Set.InjOn (fun φ : K →ₐ[F] A => fun l => φ (w l)) (Finset.univ : Finset (K →ₐ[F] A)) := by
    intro φ _ ψ _ h
    exact AlgHom.coe_ringHom_injective (w630949 hw fun l => congrFun h l)
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (K →ₐ[F] A)),
      (fun l => φ (w l)) ∈ Fintype.piFinset fun l => (Q l).roots.toFinset := by
    intro φ _
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w307765 l)]
    exact w432456 φ l
  calc Fintype.card (K →ₐ[F] A) = (Finset.univ : Finset (K →ₐ[F] A)).card := rfl
    _ ≤ (Fintype.piFinset fun l => (Q l).roots.toFinset).card :=
        Finset.card_le_card_of_injOn _ (fun φ hφ => hmaps φ hφ) hinj
    _ = ∏ l, (Q l).roots.toFinset.card := Fintype.card_piFinset _
    _ ≤ ∏ _l : Fin s, g := Finset.prod_le_prod' fun l _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w308868 l))
    _ = g ^ s := by simp

theorem w212412 {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional F K]
    {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (E : ℕ)
    (hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ E) :
    ∃ c : ℕ, c ≤ s * E ^ 2 ∧ IntermediateField.adjoin F {∑ l : Fin s, (c : K) ^ (l : ℕ) * w l} = ⊤ := by
  classical
  let H := K →ₐ[F] AlgebraicClosure K
  let R : H × H → Polynomial (AlgebraicClosure K) := fun p =>
    ∑ l : Fin s, Polynomial.C (p.1 (w l) - p.2 (w l)) * Polynomial.X ^ (l : ℕ)
  have w221876 : ∀ p : H × H, p.1 ≠ p.2 → R p ≠ 0 := by
    intro p hp h0
    apply hp
    apply AlgHom.coe_ringHom_injective
    refine w630949 hw fun l => ?_
    have h1 := congrArg (fun q => Polynomial.coeff q (l : ℕ)) h0
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single l (fun b _ hb => if_neg fun h => hb (Fin.ext h.symm)) (by simp)] at h1
    simpa [sub_eq_zero] using h1
  have w528665 : ∀ p, (R p).natDegree ≤ s := fun p => Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans l.2.le
  have w951415 : ∀ (p : H × H) (c : ℕ), (R p).eval (c : AlgebraicClosure K) =
      p.1 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) - p.2 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) := by
    intro p c
    simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_sum, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let w140197 := (Finset.univ : Finset (H × H)).filter fun p => p.1 ≠ p.2
  let w757149 : H × H → Finset ℕ := fun p =>
    (Finset.range (s * E ^ 2 + 1)).filter fun c => (R p).eval (c : AlgebraicClosure K) = 0
  have w373821 : ∀ p ∈ w140197, (w757149 p).card ≤ s := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    calc (w757149 p).card ≤ (R p).roots.toFinset.card :=
          Finset.card_le_card_of_injOn (fun c : ℕ => (c : AlgebraicClosure K))
            (fun c hc => by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (w221876 p hp')]
              exact (Finset.mem_filter.1 hc).2)
            (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ (R p).natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ ≤ s := w528665 p
  have hU : (w140197.biUnion w757149).card < (Finset.range (s * E ^ 2 + 1)).card := by
    rw [Finset.card_range]
    calc (w140197.biUnion w757149).card ≤ ∑ p ∈ w140197, (w757149 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ w140197, s := Finset.sum_le_sum w373821
      _ = w140197.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card (H × H) * s := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ E ^ 2 * s := Nat.mul_le_mul_right _ (by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul hE hE)
      _ < s * E ^ 2 + 1 := by rw [mul_comm]; exact Nat.lt_succ_self _
  obtain ⟨c, hc, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨c, Nat.lt_succ_iff.1 (Finset.mem_range.1 hc), ?_⟩
  rw [Field.primitive_element_iff_algHom_eq_of_eval' F (AlgebraicClosure K) fun x => IsAlgClosed.splits _]
  intro φ ψ hφψ
  simp only at hφψ
  by_contra w713276
  apply hcU
  rw [Finset.mem_biUnion]
  refine ⟨(φ, ψ), Finset.mem_filter.2 ⟨Finset.mem_univ _, w713276⟩, Finset.mem_filter.2 ⟨hc, ?_⟩⟩
  rw [w951415]
  exact sub_eq_zero.2 hφψ

theorem w871798 {a g s c : ℕ} (hs : s ≤ a) (hc : c ≤ s * (g ^ s) ^ 2) :
    s * (c + 1) ^ s ≤ 2 ^ (a + g + 2) ^ 16 := by
  generalize hB : a + g + 2 = B
  have w347809 : 2 ≤ B := by omega
  have hsB : s ≤ B := by omega
  have hgB : g ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h1 : c ≤ B ^ (2 * B + 1) := by
    calc c ≤ s * (g ^ s) ^ 2 := hc
      _ ≤ B * (B ^ B) ^ 2 := Nat.mul_le_mul hsB
          (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hgB s).trans (Nat.pow_le_pow_right hB1 hsB)) 2)
      _ = B ^ (2 * B + 1) := by ring
  have h2 : c + 1 ≤ B ^ (2 * B + 2) := by
    have he : B ^ (2 * B + 2) = B * B ^ (2 * B + 1) := by ring
    have hp : 1 ≤ B ^ (2 * B + 1) := Nat.one_le_pow _ _ (by omega)
    rw [he]
    nlinarith
  have h3 : s * (c + 1) ^ s ≤ B ^ (1 + (2 * B + 2) * B) := by
    calc s * (c + 1) ^ s ≤ B * (B ^ (2 * B + 2)) ^ B :=
          Nat.mul_le_mul hsB ((Nat.pow_le_pow_left h2 s).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hsB))
      _ = B ^ (1 + (2 * B + 2) * B) := by rw [← pow_mul, ← pow_succ', add_comm]
  have h4 : B ^ (1 + (2 * B + 2) * B) ≤ 2 ^ (B * (1 + (2 * B + 2) * B)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h5 : B * (1 + (2 * B + 2) * B) ≤ B ^ 16 := by
    have w911673 : B * (1 + (2 * B + 2) * B) ≤ 5 * B ^ 3 := by
      have hr : B * (1 + (2 * B + 2) * B) = 2 * B ^ 3 + 2 * B ^ 2 + B ^ 1 := by ring
      have hb1 : B ^ 1 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      have hb2 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      omega
    have h7 : 5 ≤ B ^ 13 := le_trans (by norm_num) (Nat.pow_le_pow_left w347809 13)
    have w376869 : 5 * B ^ 3 ≤ B ^ 16 := by
      calc 5 * B ^ 3 ≤ B ^ 13 * B ^ 3 := Nat.mul_le_mul_right _ h7
        _ = B ^ 16 := by rw [← pow_add]
    exact w911673.trans w376869
  exact h3.trans (h4.trans (Nat.pow_le_pow_right (by norm_num) h5))

end w221525

theorem w662403 : w221525 := by
  intro a G G' w424931 g K _ _ n z w477261
  classical
  have hT := w424931.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := w477261
  have hind : AlgebraicIndependent ℚ z := hz.1
  have law := hT.field K n z hz hn
  have am := hT.w496484 ⟨K, Fin n, z, hind⟩
  let F : IntermediateField ℚ K := gen z
  let w975828 : Fin n → F := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let w461042 : MvPolynomial (Fin n) ℤ →+* F := (aeval w975828).toRingHom
  let f : MvPolynomial (Fin n) ℤ →+* K := (aeval z).toRingHom
  have hcomp : (algebraMap F K).comp w461042 = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w461042, f]
    · intro i
      simp [w461042, w975828, f]
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
    by_contra w190203
    exact w221525.w847821 hind w190203 hq
  have w369937 : Function.Injective w461042 := by
    intro q q' h
    apply hf
    rw [← hcomp, RingHom.comp_apply, RingHom.comp_apply, h]
  have hrel : ∀ l, ∃ P : Polynomial (MvPolynomial (Fin n) ℤ), P ≠ 0 ∧ P.natDegree ≤ g ∧
      P.eval₂ ((algebraMap F K).comp w461042) (w l) = 0 := by
    intro l
    obtain ⟨H, w152520, w954584, w627908⟩ := hw l
    refine ⟨optionEquivLeft ℤ (Fin n) H, (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 w152520, ?_, ?_⟩
    · rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree H none).trans w954584.1
    · rw [hcomp, w221525.w468602]
      exact w627908
  choose P hP0 w513159 hPe using hrel
  have hint : ∀ l, IsIntegral F (w l) := fun l =>
    (show IsAlgebraic F (w l) from ⟨(P l).map w461042, (Polynomial.map_ne_zero_iff w369937).2 (hP0 l), by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hPe l⟩).isIntegral
  have w406352 : IntermediateField.adjoin F (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : gen w ≤ (IntermediateField.adjoin F (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin F (Set.range w))
    exact h1 (by rw [hgen]; exact IntermediateField.mem_top)
  haveI : FiniteDimensional F (IntermediateField.adjoin F (Set.range w)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  haveI : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq w406352).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  have hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ g ^ s := by
    refine w221525.w313299 F (AlgebraicClosure K) hgen g
      (fun l => (P l).map ((algebraMap F (AlgebraicClosure K)).comp w461042))
      (fun l => (Polynomial.map_ne_zero_iff (f := (algebraMap F (AlgebraicClosure K)).comp w461042)
        (by rw [RingHom.coe_comp]; exact (RingHom.injective _).comp w369937)).2 (hP0 l))
      (fun l => Polynomial.natDegree_map_le.trans (w513159 l)) fun φ l => ?_
    have h1 := congrArg (φ : K →+* AlgebraicClosure K) (hPe l)
    rw [Polynomial.hom_eval₂, map_zero, ← RingHom.comp_assoc, AlgHom.comp_algebraMap] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact h1
  obtain ⟨c, hc, hprim⟩ := w221525.w212412 F hgen (g ^ s) hE
  set y₀ := ∑ l : Fin s, (c : K) ^ (l : ℕ) * w l
  have hg2 : (a + g + 2) ^ 16 ≤ G^[2] g := by
    show _ ≤ G (G g)
    calc (a + g + 2) ^ 16 = ((a + g + 2) ^ 4) ^ 4 := by rw [← pow_mul]
      _ ≤ (a + G g + 2) ^ 4 := Nat.pow_le_pow_left ((hT.w609506 g).trans (by omega)) 4
      _ ≤ G (G g) := hT.w609506 (G g)
  have hsum : s * (c + 1) ^ s ≤ 2 ^ G^[2] g :=
    (w221525.w871798 hs hc).trans (Nat.pow_le_pow_right (by norm_num) hg2)
  let form : MvPolynomial (Fin s) ℤ := ∑ l : Fin s, monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ))
  have w845890 : aeval w form = y₀ := by
    simp [form, y₀, aeval_monomial, Finsupp.prod_single_index]
  have w365541 : v992012 (G^[2] g) form := by
    refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_), ?_⟩
    · refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_single_index rfl]
      have := hT.w877084 2 g
      show 1 ≤ _
      omega
    · have h := v074912.w358923.w396325 Finset.univ
        (fun l : Fin s => monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ)))
      simp only [v074912.w358923.w502933] at h
      show v074912.w358923.w661807 form ≤ _
      refine h.trans (le_trans ?_ hsum)
      calc ∑ l : Fin s, ((c : ℤ) ^ (l : ℕ)).natAbs ≤ ∑ _l : Fin s, (c + 1) ^ s :=
            Finset.sum_le_sum fun l _ => by
              rw [Int.natAbs_pow, Int.natAbs_natCast]
              exact (Nat.pow_le_pow_left (Nat.le_succ c) _).trans (Nat.pow_le_pow_right (Nat.succ_pos c) l.2.le)
        _ = s * (c + 1) ^ s := by simp
  have hq : w913216 (G^[2] g) w y₀ :=
    ⟨form, 1, w365541, w221525.w002415 _, by simp, by rw [map_one, one_mul, w845890]⟩
  have hcard : Fintype.card (Fin s) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact hs.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
  have hy₀ : w854558 (G^[3] g) z y₀ :=
    law.quot (G^[2] g) (Fin s) w y₀ hcard (fun l => w968506 (hT.w016201 2 g) (hw l)) hq
  obtain ⟨H₀, w004413, w492097, w017079⟩ := hy₀
  set P₀ := optionEquivLeft ℤ (Fin n) H₀ with w249805
  have hP₀ : P₀ ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 w004413
  have w246597 : P₀.eval₂ f y₀ = 0 := by
    rw [w249805, w221525.w468602]
    exact w017079
  have w938709 : P₀.natDegree ≤ G^[3] g := by
    rw [w249805, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H₀ none).trans w492097.1
  have w483468 : P₀.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hP₀
  have w432456 : (P₀.map f).IsRoot y₀ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact w246597
  set m := (P₀.map f).rootMultiplicity y₀
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos w483468).2 w432456
  set Q := Polynomial.derivative^[m - 1] P₀
  have w428092 : ∀ j, (Polynomial.derivative^[j] P₀).map f = Polynomial.derivative^[j] (P₀.map f) :=
    fun j => (Polynomial.iterate_derivative_map P₀ f j).symm
  have w800715 := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative w483468).1 (by omega : m - 1 < m)
  have hQe : Q.eval₂ f y₀ = 0 := by
    have h1 := w800715 (m - 1) le_rfl
    rw [← w428092, Polynomial.IsRoot, Polynomial.eval_map] at h1
    exact h1
  have w254232 : Q.derivative.eval₂ f y₀ ≠ 0 := by
    intro h0
    have w264725 : ∀ j ≤ m, (Polynomial.derivative^[j] (P₀.map f)).IsRoot y₀ := by
      intro j hj
      rcases Nat.lt_or_ge j m with hj' | hj'
      · exact w800715 j (by omega)
      · have hjm : j = m - 1 + 1 := by omega
        rw [hjm, Function.iterate_succ_apply', ← w428092, Polynomial.derivative_map, Polynomial.IsRoot,
          Polynomial.eval_map]
        exact h0
    exact lt_irrefl m ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative w483468).2 w264725)
  have w307765 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero] at w254232
    exact w254232 rfl
  have w018436 : 1 ≤ Q.natDegree := by
    by_contra hlt
    rw [Polynomial.derivative_of_natDegree_zero (by omega), Polynomial.eval₂_zero] at w254232
    exact w254232 rfl
  have w308868 : Q.natDegree ≤ G^[3] g := (Polynomial.natDegree_iterate_derivative P₀ (m - 1)).trans (by omega)
  set e := G^[3] g * G^[3] g + G^[3] g with he
  have hQb : ∀ k, v992012 e (Q.coeff k) :=
    w221525.w322671 w938709 (w221525.w284832 w492097) (m - 1)
  have hl : f Q.leadingCoeff ≠ 0 :=
    w221525.w847821 hind (Polynomial.leadingCoeff_ne_zero.2 w307765)
  have hte : G^[3] g ≤ e := by rw [he]; exact Nat.le_add_left _ _
  have w908112 : e ≤ G^[4] g := by
    have h4 : 4 * (G^[3] g * G^[3] g + G^[3] g + G^[3] g + 1) ≤ G^[4] g :=
      hT.w522362 (i := 3) (b := g) (by omega) (by omega)
    rw [he]
    linarith
  have w337467 : e * e ≤ G^[5] g := by
    have h5 : 4 * (e * e + e + e + 1) ≤ G^[5] g := hT.w522362 (i := 4) (b := g) (by omega) (by omega)
    linarith
  have h3 := hT.w877084 3 g
  have w022138 : G (G^[5] g) ≤ G' g := (w424931.le (i := 6) (by norm_num) le_rfl : G^[6] g ≤ G' g)
  have w541321 : e * e ≤ G' g := w337467.trans ((hT.w016201 1 _).trans w022138)
  set W := Q.integralNormalization with w591657
  have w939007 : W.Monic := Polynomial.monic_integralNormalization w307765
  have w703229 : w596923 (e * e) W := by
    refine ⟨?_, fun k => ?_⟩
    · rw [w591657, Polynomial.natDegree_integralNormalization]
      exact w308868.trans (hte.trans (Nat.le_mul_self e))
    · rw [w591657, Polynomial.integralNormalization_coeff]
      split_ifs
      · exact w221525.w002415 _
      · have h := w221525.w248387 (hQb k) (w221525.w266155 (hQb Q.natDegree) (Q.natDegree - 1 - k))
        refine w221525.w814784 ?_ h
        have ht : (Q.natDegree - 1 - k) + 1 ≤ e := by omega
        calc e + (Q.natDegree - 1 - k) * e = ((Q.natDegree - 1 - k) + 1) * e := by ring
          _ ≤ e * e := Nat.mul_le_mul_right e ht
  refine ⟨f Q.leadingCoeff * y₀, W, ⟨w939007, ?_, ?_, ?_⟩,
    ⟨w703229.1.trans w541321, fun k => w221525.w814784 w541321 (w703229.2 k)⟩, ?_⟩
  · show W.eval₂ f (f Q.leadingCoeff * y₀) = 0
    rw [w591657, Polynomial.integralNormalization_eval₂_leadingCoeff_mul w018436, hQe, mul_zero]
  · show W.derivative.eval₂ f (f Q.leadingCoeff * y₀) ≠ 0
    exact w221525.w699760 f w018436 hl w254232
  · set L := gen fun o : Option (Fin n) => o.elim (f Q.leadingCoeff * y₀) z
    have w811480 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have hyL : f Q.leadingCoeff * y₀ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have w204204 : F ≤ L := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w811480 i)
    have w826719 : f Q.leadingCoeff ∈ F := by
      rw [← hcomp, RingHom.comp_apply]
      exact (w461042 Q.leadingCoeff).2
    have w066542 : y₀ ∈ L := by
      have h1 : y₀ = (f Q.leadingCoeff * y₀) / f Q.leadingCoeff := by field_simp
      rw [h1]
      exact div_mem hyL (w204204 w826719)
    rw [eq_top_iff]
    intro x w229497
    clear w229497
    have hx : x ∈ IntermediateField.adjoin F {y₀} := by
      rw [hprim]
      exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact w066542
    | algebraMap r => exact w204204 r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have hq' : w913216 e z (f Q.leadingCoeff) :=
      ⟨Q.leadingCoeff, 1, hQb Q.natDegree, w221525.w002415 _, by simp, by rw [map_one, one_mul]; rfl⟩
    have hnc : Fintype.card (Fin n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
    have w239942 : w854558 (G e) z (f Q.leadingCoeff) :=
      law.quot e (Fin n) z _ hnc
        (fun i => w968506 (by omega) (v074912.w358923.w731864 z i)) hq'
    have w356582 : w854558 (G^[5] g) z (f Q.leadingCoeff) :=
      w968506 (hT.v073861 w908112 : G e ≤ G^[5] g) w239942
    have w221368 : w854558 (G^[5] g) z y₀ :=
      w968506 (hT.w496146 (by norm_num) le_rfl) ⟨H₀, w004413, w492097, w017079⟩
    exact w968506 w022138 (am (G^[5] g) _ _ w356582 w221368).2.1

end w439130.w777336
