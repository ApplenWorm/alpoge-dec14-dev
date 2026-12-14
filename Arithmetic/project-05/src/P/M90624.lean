module
public import P.M66931
import P.M35996
import P.M83746
import P.M11521
import P.M52933

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w439130.v875870 w439130.w056610
open w439130.w056610.w637777 (w968506)

namespace w694430

theorem w561755 (P : Pair) (u : Fin P.n → P.K) : P.w965591 u = v511422 P.w107538 u / ∏ i, u i := by
  unfold Pair.w965591 v511422
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem w263659 (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.w965591 u) = O.valuation (v511422 P.w107538 u) := by
  rw [w561755, map_div₀, map_prod]
  simp [hu]

theorem w604350 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : v511422 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : v511422 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem w462990 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : w678714 g z) :
    w678714 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => w968506 h (hw l), hgen⟩

theorem w695809 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : w260337 g P T) :
    w678714 (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (w037203.w293780 h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => w968506 (Nat.le_succ g) (h.2.2.1 b), P.w501751⟩

theorem w346960 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : v992012 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end w694430

open w694430 in
theorem w697949 : w694430 := by
  intro w184031 G G' hG hS hRb hSt g P T e s t b O u hR w791811 hu hunit
  obtain ⟨w982678, w241891, -, he, ht, hb, w055743, hreg⟩ := hR
  obtain ⟨w878530, w632629⟩ := hu
  have w926297 := hG.1
  have w974735 : ∀ i, g ≤ G^[i] g := fun i => w926297.w016201 i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := w926297.w877084 i g; omega
  have hn : P.n ≤ g := w037203.w293780 w982678
  let E := w911961.w328027 P T w982678.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have w751416 : v511422 P.w107538 u ≠ 0 := fun h => w632629 (by rw [w561755, h, zero_div])
  obtain ⟨hind, D, w296089, hchain⟩ := (w184031 P.K P.n P.w107538 u).2 w751416
  have w500772 := (w184031 P.K P.n D u).1 w296089
  obtain ⟨w442929, w592256⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (w695809 w982678) hind
    fun l => w968506 (Nat.le_succ g) (w878530 l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have w887369 : ∀ l, E.w889322 (G g) fun i => P.w107538 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (w926297.v269580 g).le, by rw [hcard]; exact hn.trans (w926297.v269580 g).le,
      fun i => ?_⟩
    change w854558 (G g) (P.x ∘ T) (P.w107538 l (P.x (T i)))
    rw [w241891 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have w513829 : w854558 (G^[3] g) (P.x ∘ T) (v511422 P.w107538 u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.w107538 j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (w974735 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.w107538 l) (u i) (w887369 l) (w968506 (w926297.v269580 g).le (w878530 i))
  have hc : w854558 (G^[4] g) (P.x ∘ T) (b * v511422 P.w107538 u ^ e) := by
    have hw : ∀ l, w854558 (G^[3] g) E.y (![b, v511422 P.w107538 u] l) := by
      intro l
      fin_cases l
      · exact w968506 (w974735 3) hb
      · exact w513829
    have w295639 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, v511422 P.w107538 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * v511422 P.w107538 u ^ e) =
        aeval ![b, v511422 P.w107538 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, w346960 _ w295639 ?_,
      w346960 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := w926297.w877084 3 g
    omega
  have w226696 : G (g + 1) ≤ G^[5] g :=
    (w926297.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : w854558 (G^[5] g) u (b * v511422 P.w107538 u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (w592256 (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, w854558 (G^[5] g) u (t j) := fun j =>
    w968506 w226696 ((w592256 (g + 1) le_rfl (t j)).1 (w968506 (Nat.le_succ g) (ht j)))
  by_cases w869464 : ∃ x ∈ O, w854558 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, w538510, hxs, j, hxj⟩ := w869464
    right
    have hxb : w854558 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (w592256 _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, w492350, w336925⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ w854558 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, w968506 (w926297.w324033 (by norm_num) le_rfl) hxb⟩
      · have w702711 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 w538510) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : w854558 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have w860464 := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at w860464
          exact w860464
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ w702711, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (w968506 (w926297.w324033 (by norm_num) le_rfl) hxb)).1
    have w454381 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have w666750 : v511422 P.w107538 (Function.update u j y) = D j x * v511422 P.w107538 u := by
      rw [hchain (Function.update u j y), w500772 j y, w492350]
    have w252782 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.w965591 u) < O.valuation (P.w965591 (Function.update u j y)) := by
      rw [w263659 P O hunit, w263659 P O w454381, w666750, map_mul]
      have hpos : 0 < O.valuation (v511422 P.w107538 u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 w751416
      simpa using mul_lt_mul_of_pos_right w252782 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, w454381, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using w968506 (hG.le le_rfl (by norm_num : 9 ≤ 99)) w336925
      · simpa [hl] using w968506 (hG.le (w974735 0) (by norm_num)) (w878530 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at w869464
    by_cases w573381 : 1 ≤ O.valuation (b * P.w965591 u ^ e)
    · exact Or.inl w573381
    exfalso
    push_neg at w573381
    have hvc : O.valuation (b * v511422 P.w107538 u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← w263659 P O hunit, ← map_pow, ← map_mul]
    have hOu : w032380 O u := ⟨w791811.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', w157548, w971176, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * v511422 P.w107538 u ^ e)
      (w462990 w226696 w442929) w296089 hOu (mul_ne_zero w055743 (pow_ne_zero _ w751416)) hcu hvc w869464
    have w296066 : w032380 O' t := ⟨fun q => by simpa using w157548.1 q, fun j => (hdom _ (htu j)).1 (w791811.2 j)⟩
    obtain ⟨u', w257856, hu'v⟩ := hreg O' w157548 w296066
    have hc' := (hdom _ hcu).2 hvc
    have w227209 : O'.valuation (v511422 D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (w604350 O' D w971176 fun l => (O'.valuation_le_one_iff _).1 (w257856 l).le)
    have heq : O'.valuation (b * P.w965591 u' ^ e) =
        O'.valuation (b * v511422 P.w107538 u ^ e) * O'.valuation (v511422 D u') ^ e := by
      rw [map_mul, map_pow, w263659 P O' w257856, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.w965591 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' w227209 e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end w439130.w534333
