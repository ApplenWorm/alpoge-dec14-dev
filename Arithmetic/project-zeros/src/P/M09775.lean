module

public import P.M75375
public import P.M25147
import P.M54727
import P.M04798

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]
open w903466
theorem v420153 {x x' : M.F} (h : w560912.w880964 x x') (a : ℝ) (ha : x.v008408 {a} = 0) :
    ∃ e : M.tov747052.w775052, e * e = e ∧ v747052.Sub.v945542 e ⊤ = x.step a ∧
      v747052.Sub.v945542 (1 - e) ⊤ = x'.step (-a) :=
  v747052.w009068 (h.v538817 ha)
theorem w584887 {x x' : M.F} (h : w560912.w880964 x x') (_hm : x.v463997 = 0) (S : M.Sub Unit) :
    w560912.w911999 x x' S ↔
    ∀ a, x.v008408 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.w023243 S
def v857391 (f : M.tov747052.w775052) : ℝ := w553964 (v747052.Sub.v945542 f (⊤ : M.Sub Unit))
theorem w445682 (f : M.tov747052.w775052) : 0 ≤ v857391 f := ENNReal.toReal_nonneg
theorem w794152 {f : M.tov747052.w775052} : v857391 f = 0 ↔ f = 0 := by
  rw [v857391, ← w904066.w924329]
  exact ⟨fun h => of_not_not fun w713276 =>
    (w367611 (bot_lt_iff_ne_bot.2 w713276)).ne (w629957.trans h.symm), fun h => by rw [h, w629957]⟩
theorem w776086 (f g : M.tov747052.w775052) : v857391 (f + g) ≤ v857391 f + v857391 g :=
  (w367611.monotone (v747052.Sub.w588601 f g ⊤)).trans (w904066.w617414 _ _)
theorem w561639 (f : M.tov747052.w775052) : v857391 (-f) = v857391 f :=
  congrArg w553964 (w904066.w676411 f ⊤)
theorem w606456 (f g : M.tov747052.w775052) : v857391 (f * g) ≤ v857391 f ∧ v857391 (f * g) ≤ v857391 g := by
  refine ⟨w367611.monotone (w904066.w571547 f g), ?_⟩
  rw [v857391, v857391, v747052.Sub.w135733]
  exact w904066.w047163 f _
theorem w672522 {e e' : M.tov747052.w775052} (he : e * e = e) (w681963 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : v857391 (e + e') = v857391 e + v857391 e' := by
  obtain ⟨hs, hi⟩ := w904066.w651581 (ι := Unit) he w681963 h h'
  have hm := w863387 (v747052.Sub.v945542 e (⊤ : M.Sub Unit)) (v747052.Sub.v945542 e' ⊤)
  rw [hi, w629957, add_zero] at hm
  rw [v857391, hs, hm, v857391, v857391]
theorem w902777 (f g : M.tov747052.w775052) (S : M.Sub ι) :
    w919496.v560712 (S.v945542 f : M.Sub ι) (S.v945542 g) ≤ 2 * Fintype.card ι * v857391 (f - g) := by
  have h₂ := w904066.w685047 g f S
  rw [← neg_sub, ← v857391, w561639, v857391] at h₂
  rw [w919496.w189959, v857391]
  linarith [w904066.w685047 f g S]
theorem w777323 (f : ℕ → M.tov747052.w775052)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, w553964 (v747052.Sub.v945542 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tov747052.w775052,
      Tendsto (fun n => w553964 (v747052.Sub.v945542 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  w904066.w645728 f h
theorem w509447 {J : Type*} (f : J → M.tov747052.w775052) (h : Summable fun j => v857391 (f j)) :
    ∃ g : M.tov747052.w775052, Tendsto (fun s : Finset J => v857391 (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.tov747052.w775052 := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := v857391, map_zero' := w794152.2 rfl, add_le' := w776086, neg' := w561639 }
  have : CompleteSpace M.tov747052.w775052 := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (w777323 u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem w353791 (f : M.tov747052.w775052ˣ) :
    ∃ φ : M.tov747052.Hom M.tov747052, w289513 φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.v945542 f.1 := by
  obtain ⟨φ, hφ⟩ := v747052.w353791 f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact w904066.w345205 hl.injective A, hφ⟩
theorem w074632 {Ω : Type*} [MeasurableSpace Ω] (C : w420018 Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.tov747052.w775052, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → v747052.Sub.v945542 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.w911999 S ↔ ∀ E, MeasurableSet E → v747052.Sub.v945542 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := w904066.w356107 C
  exact ⟨e, w904066.w752735 he, fun _ _ hE hF => w904066.w106372 he hE hF,
    fun _ _ hE hF hd => w904066.w963592 he hE hF hd, fun E hE => (he E hE).2.1,
    w904066.w762596 he⟩
theorem w029264 {x x' : M.F} (h : w560912.w880964 x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, w560912.w911999 x x' U)
    {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : w560912.w911999 (w860461 ι x) (w860461 ι x') S :=
  w904066.w029264 h h𝒰 hS
theorem w530824 (x : M.F) : w860461 Unit x = x := w904066.w530824 x
end w322504

end w357961
