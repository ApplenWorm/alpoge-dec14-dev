import P.M51156
import P.M88644
import P.M83746

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V.w618655
open w439130.w056610.w637777 (w586498 w968506)

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w191211 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

private theorem w069882 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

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

private theorem w813906 (hM : v074912.w466299) (hC : v074912.w373506) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (w245832 : w596923 n V) (w703229 : w596923 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW w245832 w703229 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, w069882 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, w069882 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem w165397 {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem w985201 {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (w165397 hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem w169921 {g n0 n1 w570428 : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : w570428 = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ w570428 ∧ w570428 ≤ (w570428 + 2) ^ 2 ∧ (w570428 + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact w985201 hB s0 (by norm_num)
  have s2 : w570428 + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact w985201 hB s1 (by norm_num)
  have w624511 : w570428 + 2 ≤ (g + 2) ^ 38 := by have := w165397 hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (w570428 + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left w624511 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w648121 : w777336.w377592 := by
  intro w832024 w781371 hC hM w613273 E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with w143865
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set w570428 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨w143655, hg0, hg1, w254759, h12, hT, w743664⟩ := w169921 w143865 hn1 hn2
  generalize (g + 2) ^ 200 = top at w743664 ⊢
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

end w439130.w777336
