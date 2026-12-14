module
public import P.M89751
import P.M90624

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870 w439130.w534333
open w439130.w056610 w439130.w056610.w637777

namespace w252277

theorem w335362 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem w357631 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [v939105 z hb (z.A.pow_mem ha e), w557432 z (z.A.pow_mem ha e), w557432 z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end w252277

open w252277 w439130.w534333.w694430 in
theorem w060612 : w777336.w252277 := by
  intro hPL a G G' hG w908336 g s N E P T e r n t b w807590 w820497 hs F _ _ z w hz ht
  obtain ⟨-, w241891, he, w506904, w731749, -, -⟩ := id w820497
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) w807590.1 w807590.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, w012146 (G g) P T u → w854558 (G^[5] g) (P.x ∘ T) (P.w965591 u) :=
    fun u hu => hT.w770456 w807590 w241891 hu.1
  have w728137 : ∀ u i, w012146 (G g) P T u → w854558 (G^[6] g) (P.x ∘ T) (b i * P.w965591 u ^ e) := by
    intro u i hu
    have hw : ∀ l, w854558 (G^[5] g) (P.x ∘ T) (![b i, P.w965591 u] l) := by
      intro l
      fin_cases l
      · exact w968506 (hT.w016201 5 g) (w731749 i)
      · exact hL u hu
    have w295639 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.w965591 u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.w965591 u ^ e) =
        aeval ![b i, P.w965591 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, w346960 _ w295639 ?_,
      w346960 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.w877084 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, w012146 (G g) P T u ∧ c = b i * P.w965591 u ^ e}
  have hAB : ∀ x ∈ A ∪ B, w854558 s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact w968506 (hgs 0 (by norm_num)) (w506904 j)
    · exact w968506 (hgs 6 (by norm_num)) (w728137 u i hu)
  have w107972 : ∀ O : ValuationSubring P.K, w032380 O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := w908336 g P T e r n t b w807590 w820497 O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB w107972 w (by rintro x ⟨j, rfl⟩; exact ht j)
  have w203463 : b i ∈ z.A := hz.w630204 _ (w968506 (hgs 0 (by norm_num)) (w731749 i))
  have w569935 : P.w965591 u ∈ z.A := hz.w630204 _ (w968506 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [w357631 z w569935 w203463, (hnorm _ _).1, w335362 hPL w] at hc
  have w452776 : z.val (P.w965591 u) ≠ 0 := by
    intro h0
    have w940935 : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.v422543 w807590.1.1 w940935 hz.w630204 (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w156631 : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => w968506 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, w156631, w452776, hc⟩

end w439130.w777336
