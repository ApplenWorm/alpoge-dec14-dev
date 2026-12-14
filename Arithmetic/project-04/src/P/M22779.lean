import P.M92971
import P.M99259
set_option autoImplicit false
open MvPolynomial w955610 E291425 w930540
open Fintype (card)
open scoped Classical
noncomputable section
namespace w756626.K

namespace w900565
variable {σ τ K : Type} [Field K] [Algebra w687479 K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ w687479}
theorem w530893 (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : v071449 g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact w431187 ((Finset.card_le_univ _).trans_lt c)
theorem w839670 (h : 3 ≤ g) (i : σ) : v071449 g (X i + 1 : MvPolynomial σ w687479) := by
  have := w530893 (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(w959146 (by omega)).1, (w913296 (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem w309973 (w296653 : w126738) {a : σ → K} (s : w020736 g (w001567 w687479 a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : w673381 (U 9 g) {c : τ → w687479 | aeval a (∑ i, c i • M i) = 0} := fun c c' w942729 m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ w687479 →ₐ[w687479] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := w687479) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (w296653 w687479 τ σ g l.le inferInstance).1 w687479 c' c z w942729.symm
  have e : ∀ (c : τ → w687479) (z : σ → w687479), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : v071449 g (∑ i, X (.inl i) * rename Sum.inr (M i)) := w530893 (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : w001567 w687479 a ≤ w001567 w687479 w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.w876644 (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem v952775 (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, w456828.Le j (w456828.T 0 (U 0 g)) g := fun _ => .v570375 ((w187501 0 g).trans (w456828.w433651 0 _))
  w839805 0 4 ((((x 0).add .v952775).pow (x 1)).add (((x 1).add (x 1)).add .v952775))
theorem v928440 {P : MvPolynomial σ w687479} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end w900565
open w900565
theorem w082931 (w271994 : w955294) (w296653 : w126738) : w013658 := fun K σ κ _ _ _ _ g l a => by
  have n := w900565.v952775 g
  have n' := w187501 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → w687479, c ∈ LinearMap.ker (Fintype.linearCombination w687479 a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ w687479)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := w309973 (M := X) w296653 (s.2.mono (w187501 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((w271994 w687479 σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination w687479 a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (w018871 (w018871 (c := 10) le_rfl))⟩
  have sp := v928440 d (by omega)
  have e : ∀ c : Option P.support → w687479, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) w687479)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : w687479) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := w309973 (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) w296653 (s.2.mono (w187501 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (w296653 w687479 (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have w915672 := (c2 _ (w839670 (by omega) none)).1 (by simp)
  have w905775 := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul w687479 (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at w915672
  rw [w915672, neg_one_smul, neg_add_eq_zero] at w905775
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have w582664 : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset w582664).trans (d.trans (w187501 _ _)), fun n => ?_⟩, w582664, w905775.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (w018871 (w018871 (c := 10) le_rfl)), w845910 (le_trans (by omega) (w648175 69 g))]
end w756626.K
