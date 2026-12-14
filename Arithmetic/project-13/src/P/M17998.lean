import P.M04379
import P.M10481
import P.M03507
import P.M28929

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)

namespace w030649
variable {k γ ι : Type} [Field k]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 hg hP

theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g 0 P 0
  exact h hP f

theorem w670129 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g 0 0 0
  exact h R hR

theorem w164211 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem w468602 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w186525 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ v319926 c := by
  unfold v319926
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)
  linarith

theorem w079952 {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have w462571 : (b + n + 2) ^ 2 ≤ w522146 b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (w462571.trans (hG.2 n)), hlt.trans_le (w462571.trans (hG.2 n))⟩

theorem w016201 {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (w079952 hG _).1

theorem w161048 [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (w432456 : w805659.w210951 G)
    (w484628 : w737740 b G) {d g : ℕ} {𝓛 : v963597 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.v074912 g) (hst : w960950 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * v319926 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < w522146 b g := by unfold w522146; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := w484628 (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => w586498 (w079952 hG g).1 (hsize.2.1 i))
    (w586498 hg (w721313 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [w468602, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [w164211]; conv_lhs => rw [hunique f]
  have hbound := w432456 (G (G g)) k 𝓛.γ c (a l) _
      (w670129 (w903527 hPb e))
    (by
      by_contra w264725
      push Not at w264725
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [w264725])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [v319926] using hbound

end w030649

open w030649 in
theorem w106224 : w030649 := by
  intro b G G' w424931 w432456 w484628 k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := w424931.1
  set N := G (G (G g))
  have hH := w186525 c
  have w721131 : ∑ l, ht (a l) ≤ d * (N * v319926 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * v319926 c :=
          Finset.sum_le_sum fun l _ => w161048 hG w432456 w484628 hd hsize hst hs l
      _ = d * (N * v319926 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (w079952 hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have w004267 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact w016201 hG 5 _
    exact h1.trans_le ((h4 ▸ w004267).trans (w424931.2 g))
  have w466646 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < v319926 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * v319926 c) + d * v319926 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * v319926 c := by push_cast; ring
    _ < G' g * v319926 c := mul_lt_mul_of_pos_right w466646 hpos

end w439130.v274497

end

namespace w439130.v274497
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open w351061 (ht)

namespace w279831

theorem w277364 {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have w463900 : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have w774704 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [w774704, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, w774704]
  exact div_le_div_of_nonneg_right w463900 hw.le

end w279831

open w279831 in
theorem w324796 : w111832 := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have w795580 : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have w579870 : 0 < d := hd ▸ finrank_pos
  have w639332 : ∀ l : Fin d, w913974 k d x₀ l = p.coeff l := fun l => rfl
  have w203211 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (w913974 k d x₀ l) with ha
    have w432456 : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, w795580, Finset.sum_range_succ, ← w795580, hmonic.coeff_natDegree,
          w795580, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine w356926 Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v w573381 => ?_)
      · simpa only [pow_one] using w388125 v w579870 a x₀ w432456
      · simpa only [pow_one] using w029022
            (isNonarchimedean v w573381) a x₀ w432456
    have h := w277364 Finset.univ a x₀ (Nat.cast_pos.mpr w579870) 1 hH
    have hinv : ∀ l, ht (a l) = ht (w913974 k d x₀ l) := fun l => w673216 (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have w760782 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr w579870)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have w728137 : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← w795580, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have w612204 : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have w358402 : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine w778093 (k := k) x₀ (r i)
          (w020811 (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (w913974 k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) w728137
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, w612204]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have w107972 : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (w913974 k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (w913974 k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine w356926 Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v w573381 => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := w639106 v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (w300005 v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v w573381
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact w833653 hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (w379054 hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := w277364 Finset.univ r _ (by positivity) e hH
    rw [w107972, w673216] at h
    simp only [w358402, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have w980973 : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast w579870
    have w774704 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he w774704, mul_nonneg (mul_nonneg he w774704) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he w774704) (by linarith : (0 : ℝ) ≤ d)]

end w439130.v274497

namespace w439130.v274497

theorem w459610 : w096169 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C w557112 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C w557112).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C w557112).2 w fun a l => hw a (f l)

end w439130.v274497
