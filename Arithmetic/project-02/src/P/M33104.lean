import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w508063

open Polynomial

theorem w694846 {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext i
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem w423644 {R : Type*} [CommRing R] [IsAddTorsionFree R] {p : Polynomial R}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  unfold Polynomial.Separable at hp ⊢
  rw [w694846]
  exact isCoprime_scaleRoots _ _ _ hr hp

theorem v799644 {α R : Type*} [CommRing R] {l : Filter α} (P : Polynomial (α → R))
    (h : P.map (Filter.Germ.coeRingHom l) = 0) :
    ∀ᶠ x in l, P.map (Pi.evalRingHom (fun _ => R) x) = 0 := by
  have hc : ∀ n ∈ P.support, ∀ᶠ x in l, P.coeff n x = 0 := by
    intro n _
    have h1 := congrArg (fun Q => Polynomial.coeff Q n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : ((P.coeff n : α → R) : l.Germ R) = ((0 : α → R) : l.Germ R) := h1
    exact Filter.Germ.coe_eq.1 h2
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply, Polynomial.coeff_zero]
  by_cases hn : n ∈ P.support
  · exact hx n hn
  · rw [Polynomial.notMem_support_iff.1 hn]
    rfl

theorem w264795 {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)
    (hs : O.valuation (s : K) < 1) (c : K) (n : ℤ) (hc : O.valuation c = O.valuation (s ^ n : Kˣ))
    (k : ℕ) (hk : 0 ≤ n + k) : c * (s : K) ^ k ∈ O := by
  have w713276 : O.valuation (s : K) ≠ 0 := (Valuation.ne_zero_iff _).2 s.ne_zero
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_pow, ← zpow_natCast, ← zpow_add₀ w713276]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hj, zpow_natCast]
  exact pow_le_one₀ zero_le hs.le

end w508063

namespace w508063

open Polynomial

theorem v044035 : w507138 := by
  intro _ w531746 w474288 G L _ _ hfin
  obtain ⟨-, hs1, w472461, w462571, -⟩ := w474288 G
  let pb := Field.powerBasisOfFiniteOfSeparable G.K L
  have hint : IsIntegral G.K pb.gen := pb.isIntegral_gen
  set p := minpoly G.K pb.gen with hp
  have w527694 : p.Monic := minpoly.monic hint
  have w524202 : p.Separable := Algebra.IsSeparable.isSeparable G.K pb.gen
  set d := p.natDegree with w223204
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hex : ∀ i, ∃ n : ℤ, p.coeff i = 0 ∨
      G.O.valuation (p.coeff i) = G.O.valuation (G.s ^ n : G.Kˣ) := by
    intro i
    by_cases h : p.coeff i = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ := w472461 _ h
      exact ⟨n, Or.inr hn⟩
  choose n hn using hex
  set M := ∑ i ∈ Finset.range d, (-(n i)).toNat with hM
  set r : G.K := (G.s : G.K) ^ M with hr
  have w204459 : IsUnit r := by rw [hr]; exact G.s.isUnit.pow M
  set q := p.scaleRoots r with hq
  have hqm : q.Monic := (monic_scaleRoots_iff r).2 w527694
  have w146431 : q.natDegree = d := natDegree_scaleRoots p r
  have w023209 : q.Separable := w423644 w524202 w204459
  have w639332 : ∀ i : ℕ, i < d → q.coeff i ∈ G.O := by
    intro i hi
    rw [hq, coeff_scaleRoots, hr, ← pow_mul]
    rcases hn i with h0 | w573381
    · rw [h0, zero_mul]; exact G.O.zero_mem
    · apply w264795 G.O G.s hs1 _ (n i) w573381
      have h1 : (-(n i)).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-(n j)).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
      have h2 : M ≤ M * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : ((-(n i)).toNat : ℤ) ≤ ((M * (p.natDegree - i) : ℕ) : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
  choose f hf using fun i : Fin d => (G.mem _).1 (w639332 i i.2)
  let b : ℂ → Fin d → ℂ := fun s i => f i s
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i => (hf i).1
  have w348593 : q = X ^ d + ∑ i : Fin d, C (q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hqm.as_sum, w146431]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) d]
  set cr := Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)) with w652731
  let Q : Polynomial (ℂ → ℂ) := X ^ d + ∑ i : Fin d, C (f i) * X ^ (i : ℕ)
  have hQ : Q.map cr = q.map G.ι := by
    rw [w348593]
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).2]
    rfl
  have hQs : ∀ s, Q.map (Pi.evalRingHom (fun _ => ℂ) s) = w439130.w705092.v730958 (b s) := by
    intro s
    simp [Q, b, w439130.w705092.v730958, Polynomial.map_sum]
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (w439130.w705092.v730958 (b s)).Separable := by
    obtain ⟨u, v, huv⟩ := w023209
    have hsurj : Function.Surjective cr := fun g => Filter.Germ.inductionOn g fun h => ⟨h, rfl⟩
    obtain ⟨U, hU⟩ := Polynomial.map_surjective cr hsurj (u.map G.ι)
    obtain ⟨V, hV⟩ := Polynomial.map_surjective cr hsurj (v.map G.ι)
    have h0 : (U * Q + V * derivative Q - 1).map cr = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hU, hV, hQ, Polynomial.map_one, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
    filter_upwards [v799644 _ h0] with s hs
    refine ⟨U.map (Pi.evalRingHom _ s), V.map (Pi.evalRingHom _ s), ?_⟩
    rw [← hQs, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨N, y, hN, hy, w000881⟩ := w531746 d b hb hsep
  let Y : ℂ → ℂ := fun s => y s ⟨0, hd⟩
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_pi_iff (f := fun i s => y s i)).1 hy ⟨0, hd⟩
  obtain ⟨γ, hγ⟩ := (G.range Y).2 hY.meromorphicAt
  obtain ⟨w588336, w747488, -⟩ := w462571 N hN
  have w432456 : q.eval₂ w588336 γ = 0 := by
    apply G.ι.injective
    rw [map_zero]
    have w475834 : ∀ i : Fin d, G.ι (w588336 (q.coeff i)) = cr (fun s => f i (s ^ N)) :=
      fun i => w747488 _ _ (hf i).2
    have hγ' : G.ι γ = cr Y := hγ
    calc G.ι (q.eval₂ w588336 γ)
        = cr (Y ^ d + ∑ i : Fin d, (fun s => f i (s ^ N)) * Y ^ (i : ℕ)) := by
          conv_lhs => rw [w348593]
          simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
            map_pow, map_sum, map_mul, hγ', w475834]
      _ = cr 0 := by
          apply Filter.Germ.coe_eq.2
          filter_upwards [nhdsWithin_le_nhds w000881] with s hs
          have he := congrArg (Polynomial.eval (Y s)) hs
          rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [Y])] at he
          simpa [w439130.w705092.v730958, eval_finsetSum, b, Finset.sum_apply] using he
      _ = 0 := map_zero cr
  have w709234 : w588336 r ≠ 0 := (map_ne_zero w588336).2 w204459.ne_zero
  set x := γ / w588336 r with hx
  have hpx : p.eval₂ w588336 x = 0 := by
    have h := scaleRoots_eval₂_mul (p := p) w588336 x r
    rw [hx, mul_div_cancel₀ _ w709234, ← hq, w432456] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ w709234)
  have hp0 : p ≠ 0 := w527694.ne_zero
  have w159613 : minpoly G.K pb.gen = minpoly G.K (AdjoinRoot.powerBasis hp0).gen :=
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic w527694).symm
  let w575776 : L →+* G.K :=
    (AdjoinRoot.lift w588336 x hpx).comp (pb.equivOfMinpoly (AdjoinRoot.powerBasis hp0) w159613).toRingHom
  have w781119 : ∀ a, w575776 (algebraMap G.K L a) = w588336 a := by
    intro a
    show AdjoinRoot.lift w588336 x hpx ((pb.equivOfMinpoly _ w159613) (algebraMap G.K L a)) = w588336 a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨N, hN, w575776, fun a g hg => ?_⟩
  show G.ι (w575776 (algebraMap G.K L a)) = _
  rw [w781119]
  exact w747488 a g hg

end w508063

theorem w508063 : w507138 := by
  exact w508063.v044035

end w439130.w705092.w541206.w676963
