module
public import P.M70657

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

private def w879643 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w533389 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w879643 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem w940600 {σ : Type} (P Q : MvPolynomial σ ℤ) : w879643 (P + Q) ≤ w879643 P + w879643 Q := by
  classical
  rw [w533389 (P + Q) support_add, w533389 P Finset.subset_union_left,
    w533389 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w714868 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : w879643 (monomial m c) ≤ c.natAbs := by
  classical
  rw [w533389 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem w807457 {σ : Type} (P Q : MvPolynomial σ ℤ) : w879643 (P * Q) ≤ w879643 P * w879643 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have w579418 : w879643 (0 : MvPolynomial σ ℤ) = 0 := by simp [w879643]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, w879643 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive w879643 w579418.le w940600 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive w879643 w579418.le w940600 _ _).trans
          (Finset.sum_le_sum fun b _ => (w714868 _ _).trans (Int.natAbs_mul _ _).le)
    _ = w879643 P * w879643 Q := by rw [w879643, w879643, Finset.sum_mul_sum]

private theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w069882 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w807457 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w191211 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change w879643 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [w533389 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem w878092 {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : v992012 n c) :
    w596923 n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [v992012] using hc
  · simpa using w191211 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using w191211 (σ := σ) (g := n) (m := 0) (by simp)

private theorem w813906 (hM : w466299) (hC : w373506) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (w245832 : w596923 n V)
    (w703229 : w596923 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW w245832 w703229 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, w069882 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, w069882 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (w424165 hG _))

private theorem w405602 {G : ℕ → ℕ} (hG : w767388 G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem w329055 : w431754 := by
  intro w832024 w781371 hC hM w613273 G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with w143865
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set w570428 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have w601588 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [w143865]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w286172 : n1 ≤ G (G g) := w405602 hG w601588 (by have := w424165 hG g; omega)
  have w678412 : w570428 ≤ G (G (G g)) := w405602 hG w286172 (by have := w424165 hG (G g); omega)
  have w743664 : (w570428 + 2) ^ 2 ≤ G' g := by
    have h4 : (w570428 + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := w424165 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : w570428 + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have w832365 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact w759716 hG 95 _
    exact h4.trans (w832365.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [w143865]; nlinarith
  have w254759 : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ w570428 := by rw [hn2]; nlinarith
  have hT : w570428 ≤ (w570428 + 2) ^ 2 := by nlinarith
  have w143655 : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := w832024 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, w968506 (by omega) hia.1, w968506 (by omega) hia.2,
    fun i => w968506 (by omega) (hy i), fun m hm' => w968506 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨w032096, w989068, hca, w843030, w752705, w281817, w106201⟩ := w781371 E g a ha
    obtain ⟨w246440, w103826, hcb, w759915, w703229, w222611, w630311⟩ := w781371 E g b hb
    have w614525 : w596923 n0 w989068 := w069882 (by omega) w281817
    have w642615 : w596923 n0 w103826 := w069882 (by omega) w222611
    have hc : v992012 w570428 (w032096 * w246440) := w586498 (by omega) (w248387 hca hcb)
    have hc0 : aeval E.y (w032096 * w246440) ≠ 0 := by rw [map_mul]; exact mul_ne_zero w843030 w759915
  ·
    have w432456 : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, w383021, w721042, w658320, w740870⟩ := w813906 hM hC E.y n0 w989068 _ _ _ w752705 (Polynomial.monic_X_sub_C w246440)
      w614525 (w878092 w143655 (w586498 (by omega) hcb)) w106201 (w432456 w246440)
    obtain ⟨-, w851666, w315701, w224210, w516656⟩ := w813906 hM hC E.y n0 w103826 _ _ _ w703229 (Polynomial.monic_X_sub_C w032096)
      w642615 (w878092 w143655 (w586498 (by omega) hca)) w630311 (w432456 w032096)
    obtain ⟨⟨U, hU, w623420, w510741⟩, -⟩ := w813906 hM hC E.y n1 w383021 w851666 _ _ w721042 w315701 w658320 w224210 w740870 w516656
    refine w968506 w743664 (w613273 E.y w570428 (w032096 * w246440) U (a + b) hc hc0 hU w623420 ?_)
    rw [← w510741, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, w623420, w510741⟩ := w813906 hM hC E.y n0 w989068 w103826 _ _ w752705 w703229 w614525 w642615 w106201 w630311
    refine w968506 w743664 (w613273 E.y w570428 (w032096 * w246440) U (a * b) hc hc0 hU (w069882 h12 w623420) ?_)
    rw [← w510741, map_mul]; ring_nf

end w439130.V.w618655.v074912
