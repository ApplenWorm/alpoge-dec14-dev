module
public import P.M25131
public import P.M07097
public import P.M74262
public import P.M81303

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w903466 v767560 w080701 w904492
namespace w904102
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) {k : ℕ} (E : h.w555175 k)

theorem w013512 {p : L × L} (hp : p ≠ 0) :
    E.v565840.v201174 ≤ ∑ v, w530770 (E.z v) (E.v565840.v892529 (-(E.g v 0 1), E.g v 0 0)) - w225675 (E.v565840.v892529 p) ^ 2 := by
  have h1 := E.tov999155.w264937
  have h2 := E.v565840.w439138 hp
  have h3 : ∀ v, E.v565840.w625229 (E.g v) (E.z v) (E.R v) ≤ w530770 (E.z v) (E.v565840.v892529 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (w904492.w072233 (E.det v) E.v565840 (E.z v) (E.R v) (E.int v)).2
  simp only [w904492.v999155.w943908] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem w848673 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j)) :
    E.tov999155.v498322 a = j + 1 := by
  have hc : ⌈a⌉ = (E.w492462 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [w904492.v999155.v498322, hc]
  omega

theorem w383669 : ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174 ≤ E.v565840.v201174 := by
  set f : ℝ → ℝ := fun a => (E.v565840.step a).v201174 with hf
  have w029106 : ∀ a, 0 ≤ f a := fun a => w904492.w657597.w609642 _
  have hint : Integrable f := w904492.w912438.w089183 E.v565840
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.w492462)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have w107972 : ∀ j, ∫ a in s j, f a = (E.tov999155.w629235 (j + 1)).v201174 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.tov999155.w629235 (j + 1)).v201174)
      (fun a ha => by simp only [hf]; rw [show E.v565840.step a = E.tov999155.w629235 (E.tov999155.v498322 a) from rfl,
        w848673 h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174
      = ∑ j ∈ Finset.range (2 * E.w492462), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (w107972 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.w492462), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall w029106)
    _ = E.v565840.v201174 := rfl

theorem w254167 (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem w903612 (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.w932892 ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [w904492.v999155.v957874, w254167 h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem w998333 : h.w445346 (E.w915440 0) = 0 := by
  have : h.e (Fin 0) (E.w915440 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.w445346, this, ← v622112.w772610 h.deg, v622112.w000748, zero_div]

theorem w644382 {d k R : ℝ} (w110546 : 1 ≤ d) (w578897 : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have w058584 : k ≤ k ^ 2 := by nlinarith
  have w942730 : 1 ≤ k * R := by nlinarith
  have w974756 : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have w313712 : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, w942730⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem w747688 {c1 w492462 K Λ w635617 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (w181890 : w492462 = K) (w043364 : w492462 + 1 ≤ 2 * K)
    (w546184 : 0 ≤ w635617) (w837082 : w635617 ≤ 2 * Λ) : 2 * w492462 * (c1 * (w492462 + 1) * w635617) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst w181890
  have h1 : (w492462 + 1) * w635617 ≤ (2 * w492462) * (2 * Λ) := mul_le_mul w043364 w837082 w546184 (by linarith)
  have h2 : 0 ≤ 2 * w492462 * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end w904102
end w883580.Field
