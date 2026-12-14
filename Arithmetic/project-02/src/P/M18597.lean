import P.M86133

noncomputable section

namespace w439130.w893729.v234420

namespace w689152

open Module w902588 IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (L : w325526)
include L

theorem v976526 (P : w877358 k F) : P.v121985 1 = 0 := by
  simpa using L.w041664 k F P 1 one_ne_zero

theorem v182947 (P : w877358 k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.v121985 (a ^ c) = c * P.v121985 a := by
  induction c with
  | zero => simp [v976526 L P]
  | succ c ih =>
    rw [pow_succ, L.w633397 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w926864 (P : w877358 k F) {a : F} (ha : a ≠ 0) : P.v121985 a⁻¹ = -P.v121985 a := by
  have h := L.w633397 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 L P] at h
  omega

theorem w934447 (P : w877358 k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.v121985 (f / y ^ c) = P.v121985 f - c * P.v121985 y := by
  rw [div_eq_mul_inv, L.w633397 k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    w926864 L P (pow_ne_zero _ hy), v182947 L P hy]
  ring

theorem v432712 {y : F} (hy : y ≠ 0) (P : w877358 k F) : v964276 k y P = P.v121985 y := by
  have h : (Function.support fun P : w877358 k F => P.v121985 y).Finite := L.w907986 k F y hy
  unfold v964276 v211053.v588356
  simp only [h, ↓reduceDIte]
  rfl

omit L

def w838224 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : v211053 k F :=
  (c : ℤ) • (v964276 k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [w030724 k F] in
theorem w494531 (y : F) (c : ℕ) (P : w877358 k F) :
    w838224 k y c P = c * max 0 (-(v964276 k y P)) := by
  simp [w838224]

omit [w030724 k F] in
theorem w387232 (y : F) (c : ℕ) : (w838224 k y c).v957260 = c * (v964276 k y).w438562 := by
  unfold w838224 v211053.v957260 v211053.w438562
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem w254829 {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ w169090 k (w838224 k y c) ↔
    ∀ P : w877358 k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.w335429 k F]
  refine forall_congr' fun P => ?_
  rw [w494531, v432712 L hy, L.w130204 k F P y, L.w130204 k F P f, L.w130204 k F P (f / y ^ c)]
  simp only [w877358.v494659, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, w934447 L P hf hy]
  rcases le_or_gt 0 (P.v121985 y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.v121985 y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem w694387 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (w169090 k (w838224 k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.w438562 k F y hy
  have h := L.w470990 k F (w838224 k y c) (by rw [w387232, hp]; positivity)
  rwa [w387232, hp] at h

theorem w592810 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - w236986 k F ≤ finrank k (w169090 k (w838224 k y c)) := by
  obtain ⟨_, hp⟩ := L.w438562 k F y hy
  obtain ⟨D, hD⟩ := L.w348956 k F y hy
  have h := L.w263489 k F ⟨y, D, hD⟩ (w838224 k y c)
  rw [w387232, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (w169090 k ((⟨y, D, hD⟩ : Frame k F).K - w838224 k y c)) := by positivity
  linarith

omit L

theorem w724108 {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := w030724.w059386 (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [w030724 k F] in
theorem w045961 {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section w329431

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem w090609 [∀ i, Nonempty (w877358 k (F i))] (hL : w977758 U φ Φ)
    (hQ : ∀ Q : ∀ i, w877358 k (F i), v810589 U Φ Q ∨ ∃ P : w877358 k₀ F₀, w714145 U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : w877358 k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : w877358 k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine w027198 U (fun i (Q : w877358 k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.v964276 f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end w329431

end w689152

open Module w902588 IntermediateField Filter w689152

theorem v427285 : w351401 := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (w877358 k (F i)) := fun i =>
    have := L.w807625 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.w438562 k₀ F₀ x hx
  have w974735 := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.w581873 k₀ F₀ (w838224 k₀ x (w236986 k₀ F₀ + 1))
  let b := Module.finBasis k₀ (w169090 k₀ (w838224 k₀ x (w236986 k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (w169090 k₀ (w838224 k₀ x (w236986 k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have w500537 := fun j => (w254829 L hx0 _ (f j)).mp (b j).2
  have w000881 := eventually_all.mpr fun j => w090609 U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (w500537 j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := w592810 L hx (w236986 k₀ F₀ + 1)
  filter_upwards [w974735, w000881, hind] with i h1 h2 h3
  have hy := w724108 _ h1
  refine ⟨hy, ?_⟩
  have hle := w045961 _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := w694387 L hy (w236986 k₀ F₀ + 1)
  have := L.w581873 k (F i) (w838224 k (Φ i x) (w236986 k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ w169090 k (w838224 k (Φ i x) (w236986 k₀ F₀ + 1)) := fun j =>
    (w254829 L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : w169090 k (w838224 k (Φ i x) (w236986 k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (w169090 k₀ (w838224 k₀ x (w236986 k₀ F₀ + 1))) : ℤ) ≤
      finrank k (w169090 k (w838224 k (Φ i x) (w236986 k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ w236986 k₀ F₀ := by positivity
  nlinarith

end w439130.w893729.v234420
