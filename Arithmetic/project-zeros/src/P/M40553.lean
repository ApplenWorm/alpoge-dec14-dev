module
public import P.M24901
public import P.M50558

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w052702.w632659

open w357961 w357961.w080701 w357961.w904492 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem w665947 (f g : (ZMod p)[X]) :
    w555703 (f.map (algebraMap (ZMod p) (w702044 p))) (g.map (algebraMap (ZMod p) (w702044 p))) = w555703 f g := by
  simp only [w555703, Polynomial.natDegree_map]

theorem w850233 (a b : ZMod p) :
    v455516 (algebraMap (ZMod p) (w702044 p) a) (algebraMap (ZMod p) (w702044 p) b) = v343061 (K := w702044 p) p (v455516 a b) := by
  unfold v455516
  by_cases ha : a = 0
  · simp [ha, v343061]
  · have ha' : algebraMap (ZMod p) (w702044 p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', v343061, map_div₀]

theorem w221422 : v343061 (K := w702044 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [v343061]

theorem w268072 (v : ZMod p) :
    v343061 (K := w702044 p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (w702044 p) v : w702044 p) : OnePoint (w702044 p)) := by
  simp [v343061]

theorem w977780 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    v482624 f g (v343061 (K := w702044 p) p x) = v343061 (K := w702044 p) p (w689577 f g x) := by
  unfold v482624 w206950
  cases x with
  | infty =>
    rw [w221422]
    simp only [w689577, OnePoint.elim_infty, w665947, Polynomial.coeff_map]
    exact w850233 _ _
  | coe v =>
    rw [w268072]
    simp only [w689577, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact w850233 _ _

theorem w757098 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    w465446 (v343061 (K := w702044 p) p x) (f.map (algebraMap (ZMod p) (w702044 p))) (g.map (algebraMap (ZMod p) (w702044 p))) =
      (w465446 x f g).map (algebraMap (ZMod p) (w702044 p)) := by
  cases x with
  | infty =>
    rw [w221422]
    simp only [w465446, OnePoint.elim_infty]
  | coe v =>
    rw [w268072]
    simp only [w465446, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem w461387 (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    w698702 (v343061 (K := w702044 p) p x) D (q.map (algebraMap (ZMod p) (w702044 p))) = w698702 x D q := by
  cases x with
  | infty =>
    rw [w221422]
    simp only [w698702, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [w268072]
    simp only [w698702, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (w702044 p)).injective v).symm

theorem w977583 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : w689577 f g x = x) :
    v482624 f g (v343061 (K := w702044 p) p x) = v343061 (K := w702044 p) p x ∧
      w644355 f g (v343061 (K := w702044 p) p x) = w698702 x (w555703 f g) (w465446 x f g) := by
  have h1 := w977780 f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold w644355
  rw [h1]
  exact (congrArg (w698702 (v343061 (K := w702044 p) p x) (w555703 f g)) (w757098 f g x)).trans (w461387 _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem w123757 : w555703 (1 : k[X]) X = 1 := by
  simp [w555703]

theorem w671950 (x : OnePoint k) : w689577 (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [w689577, w123757, v455516, Polynomial.coeff_one]
  | coe v => simp [w689577, v455516]

theorem w397805 (x : OnePoint k) : w698702 x 1 (w465446 x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [w698702, w465446]
  | coe v => simp [w698702, w465446, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section w739280

variable {p : ℕ} [Fact p.Prime]

theorem w033986 : Function.Injective fun v : Fin 3 => v617641.v500975 p (v253188 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [v617641.v500975, v253188] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem w098058 (v : Fin 3) : w812163 p (v617641.v500975 p (v253188 v)) = v := by
  have hinj := w033986 (p := p)
  unfold w812163
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem w923632 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ w747023 p, f (w812163 p x) = ∑ v, f v := by
  classical
  unfold w747023
  rw [Finset.sum_image (fun a _ b _ h => w033986 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [w098058]

theorem w724982 : (w747023 p).card = 3 := by
  classical
  unfold w747023
  rw [Finset.card_image_of_injective _ w033986]
  simp

theorem w013365 {x : OnePoint (ZMod p)} (hx : x ∈ w747023 p) : v617641.v500975 p (v253188 (w812163 p x)) = x := by
  classical
  unfold w747023 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [w098058]

theorem w983727 (v : Fin 3) : v617641.v500975 p (v253188 v) ∈ w747023 p := by
  classical
  unfold w747023
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem w505798 (x : OnePoint (ZMod p)) : ∃ t : v617641, v617641.v500975 p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end w739280

end w920300.Filter.w052702.w632659
