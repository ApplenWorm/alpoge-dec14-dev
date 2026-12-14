import P.M02337
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace w341306.w776185
namespace E7
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def w236842 (N : S → ℝ) : Submodule ℂ (Module.End ℂ S) where
  carrier := {X | ∃ C, ∀ u, ‖X u‖ ≤ C * N u}
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun u => (norm_add_le _ _).trans ((add_le_add (h u) (h' u)).trans_eq (add_mul _ _ _).symm)⟩
  zero_mem' := ⟨0, fun u => by simp⟩
  smul_mem' := fun a X ⟨C, h⟩ => ⟨‖a‖ * C, fun u => (norm_smul a (X u)).trans_le
    ((mul_le_mul_of_nonneg_left (h u) (norm_nonneg a)).trans_eq (mul_assoc _ _ _).symm)⟩
theorem v417229 {G : Set (Module.End ℂ S)} (a : Module.End ℂ S) (h : ∀ X ∈ G, a * X - X * a ∈ Submodule.span ℂ G) :
    ∀ X ∈ Submodule.span ℂ G, a * X - X * a ∈ Submodule.span ℂ G :=
  Submodule.span_le (p := (Submodule.span ℂ G).comap (LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a)) |>.2 h
theorem w312174 {x y : S} {b : ℝ} (e : ‖x‖ * ‖x‖ = ‖y‖ * ‖y‖ + b * b) : ‖y‖ ≤ ‖x‖ :=
  (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ((le_add_of_nonneg_right (mul_self_nonneg b)).trans_eq e.symm)
theorem v076777 {D D' X : Module.End ℂ S} (a : v393366 D D') (sq : D * D = 0) (h : X ∈ w236842 (w687516 D D')) : ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖(D + D') u‖) := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C| * 2, fun u => (h u).trans ?_⟩
  have z : ⟪D u, D' u⟫_ℂ = 0 := by rw [← a, ← Module.End.mul_apply, sq, LinearMap.zero_apply, inner_zero_left]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
  have h1 : ‖D u‖ ≤ ‖D u + D' u‖ := w312174 e
  have h2 : ‖D' u‖ ≤ ‖D u + D' u‖ := w312174 (e.trans (add_comm _ _))
  have n := norm_nonneg u
  rw [mul_assoc, LinearMap.add_apply]
  exact mul_le_mul (le_abs_self C) (by unfold w687516; linarith) (by unfold w687516; positivity) (abs_nonneg C)
end E7

open E7 in
theorem w261766 : v602443 → w383703 → w540370 → v873513 → w325652 := by
  intro la w488808 ga fr n S _ _ M d F d2 hF ⟨w747348, w583709⟩
  have L := la n S M
  have K := w488808 n S M F
  let G : Set (Module.End ℂ S) := {X | (∃ g : w704041 n, (∃ k ≤ d - 1, g.IsHomogeneous k) ∧ (X = M.m g ∨ X = M.m' g)) ∨ ∃ i, X = M.c i ∨ X = M.c' i}
  let Y := Submodule.span ℂ G
  have w258636 : ∀ {g : w704041 n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ Y ∧ M.m' g ∈ Y := fun l h =>
    ⟨Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inl rfl⟩), Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inr rfl⟩)⟩
  have w281531 : ∀ i, M.c i ∈ Y ∧ M.c' i ∈ Y := fun i => ⟨Submodule.subset_span (.inr ⟨i, .inl rfl⟩), Submodule.subset_span (.inr ⟨i, .inr rfl⟩)⟩
  have yp : ∀ i, M.p i ∈ Y ∧ M.p' i ∈ Y := fun i => ⟨Y.smul_mem _ (Y.sub_mem (w281531 _).1 (w281531 _).2), Y.smul_mem _ (Y.sub_mem (w281531 _).2 (w281531 _).1)⟩
  have w253539 : ∀ {a X : Module.End ℂ S}, Commute a X → a * X - X * a ∈ Y := fun h => by rw [h.eq, sub_self]; exact Y.zero_mem
  have w040275 : ∀ {a X : Module.End ℂ S}, X * a - a * X ∈ Y → a * X - X * a ∈ Y := fun h => by rw [← neg_sub]; exact Y.neg_mem h
  have w223984 : ∀ i j, M.c i * M.c' j - M.c' j * M.c i ∈ Y := fun i j => by
    rw [M.alg.w038574]
    split_ifs
    · exact map_one M.m ▸ (w258636 (Nat.zero_le _) (isHomogeneous_one _ _)).1
    · exact Y.zero_mem
  have w093081 : ∀ i, ∀ X ∈ G, M.c i * X - X * M.c i ∈ Y ∧ M.c' i * X - X * M.c' i ∈ Y := by
    rintro i X (⟨g, ⟨k, l, h⟩, e⟩ | ⟨j, rfl | rfl⟩)
    · have q := fun i => w258636 ((Nat.sub_le k 1).trans l) (h.pderiv (i := i))
      rcases i with i | i <;> rcases e with rfl | rfl
      · exact ⟨(L.cm i g).1 ▸ (q i).1, w253539 (L.cm i g).2.2.1⟩
      · exact ⟨w253539 (L.w738687 i g).2.1, w040275 ((L.w738687 i g).2.2.2 ▸ (q i).2)⟩
      · exact ⟨w253539 (L.cm i g).2.1, w040275 ((L.cm i g).2.2.2 ▸ (q i).1)⟩
      · exact ⟨(L.w738687 i g).1 ▸ (q i).2, w253539 (L.w738687 i g).2.2.1⟩
    · exact ⟨w253539 (M.alg.comm i j), w040275 (w223984 j i)⟩
    · exact ⟨w223984 i j, w253539 (M.alg.comm' i j)⟩
  let W := w236842 (w687516 (M.D F) (M.D' F))
  have w965897 : ∀ {g : w704041 n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ W ∧ M.m' g ∈ W := fun l h =>
    ⟨w747348 _ (h.totalDegree_le.trans l), (w747348 _ (h.totalDegree_le.trans l)).imp fun _ q u => (L.w901410 _ u).trans_le (q u)⟩
  have wp : ∀ i, M.p i ∈ W ∧ M.p' i ∈ W := fun i => ⟨w583709 i, (w583709 i).imp fun _ q u => (L.w103188 _ u).trans_le (q u)⟩
  have w885804 : Y ≤ W := Submodule.span_le.2 (by
    rintro X (⟨g, ⟨k, l, h⟩, rfl | rfl⟩ | ⟨j, e⟩)
    · exact (w965897 l h).1
    · exact (w965897 l h).2
    have q := fun i => w965897 (show 1 ≤ d - 1 by omega) (isHomogeneous_X ℂ i)
    rcases j with i | i <;> rcases e with rfl | rfl
    · rw [show M.c (.inl i) = M.p i + (1 / 2 : ℂ) • M.m' (X i) by rw [L.X', v827334.p]; module]
      exact W.add_mem (wp i).1 (W.smul_mem _ (q i).2)
    · rw [show M.c' (.inl i) = M.p' i + (1 / 2 : ℂ) • M.m (X i) by rw [M.w593980, v827334.p']; module]
      exact W.add_mem (wp i).2 (W.smul_mem _ (q i).1)
    · rw [show M.c (.inr i) = (1 / 2 : ℂ) • M.m (X i) - M.p' i by rw [M.w593980, v827334.p']; module]
      exact W.sub_mem (W.smul_mem _ (q i).1) (wp i).2
    · rw [show M.c' (.inr i) = (1 / 2 : ℂ) • M.m' (X i) - M.p i by rw [L.X', v827334.p]; module]
      exact W.sub_mem (W.smul_mem _ (q i).2) (wp i).1)
  let H : Set (Module.End ℂ S) := {Z | ∃ E X, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) ∧ (∀ u, ‖E u‖ ≤ ‖u‖) ∧ X ∈ Y ∧ Z = E * X}
  let B := Submodule.span ℂ H
  have be : ∀ s, ∀ X ∈ Y, M.e s * X ∈ B ∧ M.e' s * X ∈ B := fun s X h =>
    ⟨Submodule.subset_span ⟨_, _, fun i => ⟨(M.w382967 s i).1, (M.w382967 s i).2.1⟩, fun u => (L.enorm s u).1, h, rfl⟩,
      Submodule.subset_span ⟨_, _, fun i => (M.w382967 s i).2.2, fun u => (L.enorm s u).2, h, rfl⟩⟩
  have w246440 : ∀ a, (∀ E, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) → Commute E a) → (∀ X ∈ G, a * X - X * a ∈ Y) → ∀ Z ∈ B, a * Z - Z * a ∈ B :=
    fun a h1 h2 => v417229 a (by
      rintro _ ⟨E, X, e1, e2, x, rfl⟩
      exact Submodule.subset_span ⟨E, _, e1, e2, v417229 a h2 X x, by rw [← mul_assoc, ← (h1 E e1).eq, mul_sub, mul_assoc, mul_assoc]⟩)
  have w202979 : B ≤ W := Submodule.span_le.2 (by
    rintro _ ⟨E, X, -, e2, x, rfl⟩
    exact (w885804 x).imp fun _ q u => (e2 _).trans (q u))
  have q := fun i => w258636 le_rfl (hF.pderiv (i := i))
  obtain ⟨m, C, h1, h2⟩ := ga _ S M.c M.c' M.π (M.D F + M.D' F) B M.alg M.top M.w172687
    (fun u v => by rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, K.adj, K.adj.symm, add_comm])
    (B.add_mem (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).1).1) (B.sum_mem fun i _ => (be _ _ (yp i).2).1))
      (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).2).2) (B.sum_mem fun i _ => (be _ _ (yp i).1).2)))
    (fun i => Submodule.subset_span ⟨1, _, fun _ => ⟨Commute.one_left _, Commute.one_left _⟩, fun _ => le_rfl, (w281531 i).1, (one_mul _).symm⟩)
    (fun Z z i => ⟨w246440 _ (fun _ e => (e i).1) (fun X x => (w093081 i X x).1) Z z, w246440 _ (fun _ e => (e i).2) (fun X x => (w093081 i X x).2) Z z⟩)
    fun Z z => v076777 K.adj K.sq (w202979 z)
  exact fr S _ _ _ C K.adj K.sq (M.alg.symm m) (M.alg.idem m m le_rfl).1 (M.top.fin m) h1 h2

end w341306.w776185
