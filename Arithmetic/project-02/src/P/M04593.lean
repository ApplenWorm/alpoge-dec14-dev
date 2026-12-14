import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w255467 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) (c : k) :
    X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem w073174 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (hw : w ∈ v673867 n₀ n₁) :
    2 ≤ w ∧ w ≤ 2 * n₀ + n₁ + 1 := by
  simp only [v673867, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

theorem w514595.mono {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {s w w' L : ℕ} (h : w514595 X s w L)
    (hw : w' ≤ w) : w514595 X s w' L := by
  have : s * w' * v957260 X ≤ s * w * v957260 X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  unfold w514595 at *
  omega

theorem v359387.v509008 {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : v359387 X w f) (i : Fin r) : f i ∈ X.R w 0 := h.2 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem v059528 (sp : v234420.v602443) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K)
    {g : ℕ} (hg : w236986 k K = g) (h2 : 2 ≤ g) :
    (∃ f : Fin g → K, v359387 X 1 f) ∧ ∀ w ≥ 2, ∃ f : Fin (dim g w) → K, v359387 X w f := by
  subst hg
  have aux (w r : ℕ) (h : finrank k (X.R w 0) = r) : ∃ f : Fin r → K, v359387 X w f := by
    have := (sp.dim k K X w h2).1
    let e := finBasisOfFinrankEq k (X.R w 0) h
    refine ⟨fun i => e i, e.linearIndependent.map' (X.R w 0).subtype (Submodule.ker_subtype _), ?_⟩
    have := congrArg (Submodule.map (X.R w 0).subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact ⟨aux 1 _ ((sp.dim k K X 1 h2).2.1 rfl), fun w hw => aux w _ ((sp.dim k K X w h2).2.2 hw)⟩

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
  {σ : ∀ i, w877358 k₀ F₀ → w877358 k (F i)} {X₀ : Frame k₀ F₀} {X : ∀ i, Frame k (F i)}

theorem w019365 (hσ : w238469 U φ Φ σ) {r M : ℕ} (Q : Fin M → w877358 k₀ F₀) (f : Fin r → F₀) :
    ∀ᶠ i in U, w479701 (fun j => σ i (Q j)) (fun j => Φ i (f j)) = (w479701 Q f).map (φ i) := by
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun j => hσ.val (Q j) (f a)] with i h
  ext a j
  exact h a j

theorem w574793 (hσ : w238469 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) {M : ℕ} (Q : Fin M → w877358 k₀ F₀) :
    ∀ᶠ i in U, (fun j => (σ i (Q j)).val (X i).x) = fun j => φ i ((Q j).val X₀.x) := by
  filter_upwards [eventually_all.mpr fun j => hσ.val (Q j) X₀.x, hX] with i h1 h2
  rw [h2]
  exact funext h1

theorem w572941 (h : w722995 (U : Filter I) (B := fun _ => k) φ) :
    ∀ᶠ i in U, ∀ (p : Prop) [Decidable p], φ i (if p then 1 else 0) = if p then 1 else 0 := by
  filter_upwards [h.one, h.v665726] with i h1 h2 p _
  split_ifs
  exacts [h1, h2]

theorem w815267 (h : w722995 (U : Filter I) (B := fun _ => k) φ) {s : ℕ} (b : Fin s → k₀) (n : ℕ) :
    ∀ᶠ i in U, ((n : k) ∉ Set.range fun j => φ i (b j)) ↔ (n : k₀) ∉ Set.range b := by
  filter_upwards [h.natCast n, eventually_all.mpr fun j => h.v453672 (b j) n] with i h1 h2
  rw [← h1]
  exact not_congr (exists_congr h2)

theorem w284150 (hl : w977758 U φ Φ) (z : F₀) (l l' : ℕ) : ∀ᶠ i in U, Φ i (l' + (z - l)⁻¹) = l' + (Φ i z - l)⁻¹ := by
  filter_upwards [hl.hom.add l' (z - l)⁻¹, hl.hom.v308409 (z - l), hl.hom.v121055 z l, hl.hom.natCast l, hl.hom.natCast l']
    with i h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable [w030724 k₀ F₀] [∀ i, w030724 k (F i)]

theorem w083750 (sp : v234420.v602443) (hl : w977758 U φ Φ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) :
    ∀ᶠ i in U, v957260 (X i) = v957260 X₀ := by
  filter_upwards [sp.degree I U k₀ F₀ k F φ Φ hl X₀.x (w255467 X₀), hX] with i h1 h2
  rw [v957260, h2]
  exact h1.2

theorem w436134 (sp : v234420.v602443) (hl : w977758 U φ Φ) (hσ : w238469 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    {s M L : ℕ} {b : Fin s → k₀} {Q : Fin M → w877358 k₀ F₀} (h : Set.range Q = w623496 X₀ b L) :
    ∀ᶠ i in U, (Set.range fun j => σ i (Q j)) = w623496 (X i) (fun j => φ i (b j)) L := by
  filter_upwards [((sp.w084097 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2 s b L).2] with i hi
  rw [hi, ← h, ← Set.range_comp]
  rfl

end w439130.w893729.v999155
