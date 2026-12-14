import P.M40050
import P.M32220

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w204297

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F)

theorem w389767 (hP : w478370) {a : Derivation ℤ F F} {D D' : Finset (w877358 k F)} {N N' : ℕ}
    (h : w071360 a D (fun P => P.v901826) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    w071360 a D' (fun P => P.v901826) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.w826404 (by omega) (h.1 P hm).2⟩
  · exact ⟨P.w768506 hP, P.w826404 (by omega) (h.2 P hm)⟩

omit [w030724 k F] in
theorem w326206 {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : w076961 d a) (ha' : w076961 d' a') :
    w076961 (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [w030724 k F] in
theorem v229450 (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : w076961 d a) :
    w076961 (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem w414910 (hP : w478370) (w820497 : w089938) (w825365 : w325313) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : w076961 d a) : ∃ (D : Finset (w877358 k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, w076561 X a q = ∑ P ∈ D', P.v010477 P.v901826 (-1) (q / X.D P.v901826 ^ 2 * a P.v901826) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := w820497 k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact w825365 k F X d a D' _ N' ha (w389767 hP h hD (by omega) (by omega)) q hq

theorem w353927 (hL : w325526) (hCf : w186646) (w820497 : w089938) (w825365 : w325313) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : w076961 d a) (ha' : w076961 d' a') (q : F) (hq : q ∈ X.R 2 0) :
    w076561 X (a + a') q = w076561 X a q + w076561 X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := w414910 X hL.w477299 w820497 w825365 ha
  obtain ⟨D₂, N₂, e₂⟩ := w414910 X hL.w477299 w820497 w825365 ha'
  obtain ⟨D₃, N₃, e₃⟩ := w414910 X hL.w477299 w820497 w825365 (w326206 ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.w768506 hL.w477299)).1 _ _ _

theorem w839826 (hL : w325526) (hCf : w186646) (w820497 : w089938) (w825365 : w325313) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : w076961 d a) (q : F) (hq : q ∈ X.R 2 0) :
    w076561 X (algebraMap k F c • a) q = c * w076561 X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := w414910 X hL.w477299 w820497 w825365 ha
  obtain ⟨D₂, N₂, e₂⟩ := w414910 X hL.w477299 w820497 w825365 (v229450 c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.w768506 hL.w477299)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem w926968 (hL : w325526) (hCf : w186646) (w820497 : w089938) (w825365 : w325313) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : w076961 d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    w076561 X a (q + q') = w076561 X a q + w076561 X a q' := by
  obtain ⟨D, N, e⟩ := w414910 X hL.w477299 w820497 w825365 ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.w768506 hL.w477299)).1 _ _ _

theorem w278849 (hL : w325526) (hCf : w186646) (w820497 : w089938) (w825365 : w325313) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : w076961 d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    w076561 X a (c • q) = c * w076561 X a q := by
  obtain ⟨D, N, e⟩ := w414910 X hL.w477299 w820497 w825365 ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.w768506 hL.w477299)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem w230619 (hL : w325526) (w617083 : w348560) (f q : F) : w076561 X (v048733 X f) q = 0 := by
  have h : ∀ P : w877358 k F, X.v163401 P (q * v048733 X f P.v901826 / X.D P.v901826) = X.v163401 P (q * f) := fun P => by
    rw [((w617083 k F X).2.1 f).2]
    have := Frame.w489988 hL.w041664 hL.w348956 hL.w302471 X P (P.w768506 hL.w477299)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.w414093 k F X (q * f)
  unfold w076561
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem w074847 (hL : w325526) (hCf : w186646) (w617083 : w348560) (w820497 : w089938) (w825365 : w325313)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : w076961 d a) (ha' : w076961 d a') (q : F)
    (hq : q ∈ X.R 2 0) : w076561 X a' q = w076561 X a q := by
  rw [((w617083 k F X).2.2.2 d a ha).1 a' ha', w353927 X hL hCf w820497 w825365 ha ((w617083 k F X).2.1 _).1 q hq,
    w230619 X hL w617083, add_zero]

end w204297

open w204297 in
theorem w983585 : w855594 := by
  intro hL hCf w617083 w820497 w825365 k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((w617083 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => w076561 X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← w074847 X hL hCf w617083 w820497 w825365 (hA (d + d')).1 (w326206 (hA d).1 (hA d').1) q q.2,
      w353927 X hL hCf w820497 w825365 (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← w839826 X hL hCf w820497 w825365 c (hA d).1 q q.2]
    exact (w074847 X hL hCf w617083 w820497 w825365 (hA (c • d)).1 (v229450 c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact w926968 X hL hCf w820497 w825365 (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact w278849 X hL hCf w820497 w825365 (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact w074847 X hL hCf w617083 w820497 w825365 (hA d).1 ha q q.2

end w439130.w902588.v581810
