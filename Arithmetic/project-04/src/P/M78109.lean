import P.M43977
import P.M54753
import P.M34353
set_option autoImplicit false

noncomputable section
namespace w803620.w824401
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem w631197 : w803620.w158587 := by
  intro w676138 _ deg w464340 bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := w464340 N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, w005195, w504903, ev⟩ := v940843 (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, w293545, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, w357546, w582664, w425015, h⟩ := pull w676138 (fun O o => w803620.w695254.w271831 O o _) w005195 w504903 tb w293545
  have w280975 : ∀ P, aeval w005195 P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K w357546.fg σ y E w357546 w005195 w582664 w504903 fun θ hθ => opt w357546.tb θ fun n e => hB X cut K w005195 w280975 n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (w582664 ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := w083519 ξ W (v703907 D m) (hm n m (mm n nN) k W z D w281695 gt tb w293545) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ w425015) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := w877684 w005195 c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end w803620.w824401
