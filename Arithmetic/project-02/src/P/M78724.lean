module
public import P.M89751
import P.M90624

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870 w439130.w534333
open w439130.w056610 w439130.w056610.w637777

namespace w694430

theorem w468220 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : w589514 a g z) : w589514 a g' z := by
  obtain ⟨hb, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hb, hn, s, hs, w, fun l => w968506 h (hw l), hgen⟩

theorem w338296 {a g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : w790775 a P T)
    (h : w260337 g P T) : w589514 a g (P.x ∘ T) :=
  ⟨hT.1, hT.2.1, P.M + 1, hT.2.2, P.x, h.2.2.1, P.w501751⟩

end w694430

open w694430 w439130.w534333.w694430 in
theorem w697949 : w777336.w694430 := by
  intro w184031 a G G' hG hRb hSt g P T e s t b O u w807590 hR w791811 hu hunit
  obtain ⟨w982678, w241891, -, he, ht, hb, w055743, hreg⟩ := hR
  obtain ⟨w878530, w632629⟩ := hu
  have hT := hG.1
  have w974735 : ∀ i, g ≤ G^[i] g := fun i => hT.w016201 i g
  have law := hT.field P.K P.n (P.x ∘ T) w807590.1 w807590.2.1
  have am := hT.w496484 ⟨P.K, Fin P.n, P.x ∘ T, w807590.1.1⟩
  have w751416 : v511422 P.w107538 u ≠ 0 := fun h => w632629 (by rw [w561755, h, zero_div])
  obtain ⟨hind, D, w296089, hchain⟩ := (w184031 P.K P.n P.w107538 u).2 w751416
  have w500772 := (w184031 P.K P.n D u).1 w296089
  obtain ⟨w442929, w592256⟩ := hRb g P.K P.n (P.x ∘ T) u (w338296 w807590 w982678) hind w878530
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (am g b b hb hb).2.2.2.2.2 m hm
  have w197245 : ∀ l i, w854558 (G g) (P.x ∘ T) (P.w107538 l ((P.x ∘ T) i)) := by
    intro l i
    change w854558 _ _ (P.w107538 l (P.x (T i)))
    rw [w241891 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have w513829 : w854558 (G^[3] g) (P.x ∘ T) (v511422 P.w107538 u) :=
    law.det (G (G g)) (Matrix.of fun i j => P.w107538 j (u i))
      fun i j => law.deriv (G g) (P.w107538 j) (u i) (w197245 j) (w968506 (w974735 1) (w878530 i))
  have hc : w854558 (G^[4] g) (P.x ∘ T) (b * v511422 P.w107538 u ^ e) := by
    have hw : ∀ l, w854558 (G^[3] g) (P.x ∘ T) (![b, v511422 P.w107538 u] l) := by
      intro l
      fin_cases l
      · exact w968506 (w974735 3) hb
      · exact w513829
    have w295639 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, v511422 P.w107538 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * v511422 P.w107538 u ^ e) =
        aeval ![b, v511422 P.w107538 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[3] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, w346960 _ w295639 ?_,
      w346960 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.w877084 3 g
    omega
  have hcu : w854558 (G^[5] g) u (b * v511422 P.w107538 u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (w592256 (G^[4] g) (w974735 4) _).1 hc
  have w226696 : G g ≤ G^[5] g := hT.w496146 (i := 1) (by norm_num) le_rfl
  have htu : ∀ j, w854558 (G^[5] g) u (t j) := fun j =>
    w968506 w226696 ((w592256 g le_rfl (t j)).1 (ht j))
  by_cases w869464 : ∃ x ∈ O, w854558 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, w538510, hxs, j, hxj⟩ := w869464
    right
    have hxb : w854558 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (w592256 _ ((w974735 6).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, w492350, w336925⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ w854558 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, w968506 (hT.w496146 (by norm_num) le_rfl) hxb⟩
      · have w702711 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 w538510) hx1
        have h1 : w854558 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have w860464 := (am (G^[7] g) x x hxb hxb).2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at w860464
          exact w860464
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ w702711, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (am (G^[8] g) 1 x h1 (w968506 (hT.w496146 (by norm_num) le_rfl) hxb)).1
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
      · simpa using w968506 (hG.le (by norm_num : 9 ≤ 99) le_rfl) w336925
      · simpa [hl] using w968506 (hG.le (i := 0) (by norm_num) le_rfl) (w878530 l)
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
      (w468220 w226696 w442929) w296089 hOu (mul_ne_zero w055743 (pow_ne_zero _ w751416)) hcu hvc w869464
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

end w439130.w777336
