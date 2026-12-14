import P.M13512

set_option autoImplicit false

noncomputable section
namespace w581521.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure w111766 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def w553413 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace w111766
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem w128473 (x y : G) : w553413 κ θ x y = -κ x (θ y) := rfl
variable (C : w111766 κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem v308409 (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem w705123 (x y : G) : w553413 κ θ x y = w553413 κ θ y x := by rw [w128473, w128473, C.symm, C.iso]
theorem w226964 (x y : G) : w553413 κ θ (θ x) (θ y) = w553413 κ θ x y := by rw [w128473, w128473, C.iso, C.sq]
theorem w274802 (a x y : G) : w553413 κ θ ⁅a, x⁆ y = -w553413 κ θ x ⁅θ a, y⁆ := by rw [w128473, w128473, C.v308409, C.lie, C.sq]
theorem v308542 {x : G} (h : x ≠ 0) : 0 < w553413 κ θ x x := neg_pos.2 (C.pos x h)
theorem w374192 (x : G) : 0 ≤ w553413 κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.v308542 h).le
theorem w562895 {x : G} (h : w553413 κ θ x x = 0) : x = 0 := by_contra fun n => (C.v308542 n).ne' h
theorem v015092 (x y : G) : w553413 κ θ x y ^ 2 ≤ w553413 κ θ x x * w553413 κ θ y y := by
  have := discrim_le_zero (a := w553413 κ θ x x) (b := 2 * w553413 κ θ x y) (c := w553413 κ θ y y) fun t => by
    have := C.w374192 (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.w705123 y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem w545496 {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem w775305 {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    w553413 κ θ x y = 0 := by
  have := C.w274802 h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem v970097 {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ w553413 κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.w274802, smul_eq_mul]
  linarith [C.w374192 ⁅θ e, u⁆]

@[reducible] def v537254 : InnerProductSpace.Core ℝ G where
  inner x y := w553413 κ θ x y
  conj_inner_symm x y := C.w705123 y x
  re_inner_nonneg := C.w374192
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.w562895

variable [FiniteDimensional ℝ G]
theorem w471465 {h : G} (p : θ h = -h) : w858046 h := by
  letI := C.v537254.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.v537254.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.w274802 h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, w553413 κ θ u (x - r) = 0 := by
  letI := C.v537254.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.v537254.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem v840495 (x y : G) : w553413 κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ w553413 κ θ x x * w553413 κ θ y y := by
  letI := C.v537254.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.v537254.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : w553413 κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [w128473, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.w705123 _ _).trans (C.w274802 _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.v015092 y ⁅θ x, b i⁆
  show w553413 κ θ _ _ * w553413 κ θ _ _ ≤ w553413 κ θ _ _ * _
  rw [C.w705123 (b i), C.w274802]
  linarith
end w111766

theorem w223388 [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : w858046 h) (s : w397177 h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := w502878 d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem v395425 {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  w221971 : ∀ i j, ⁅e i, e j⁆ = 0
  w160708 : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  w433116 : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅v674267 e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure w806778 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends w111766 κ θ where
  fix : θ y = y
  w481399 : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = w196953.v840495 e (θ ∘ e) l
structure w279396 (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  w641148 : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.v314753 (O : Or θ y e) (i j : Fin r) : ⁅v674267 e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact w396352 (O.w221971 i j) (by rw [← lie_skew, Function.comp_apply, O.w160708 j i (Ne.symm n), neg_zero])
theorem Or.w671154 (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅w196953.v840495 e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using w196953.w619060 (fun i => O.v314753 i j) l
theorem Or.v629579 (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • v674267 e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.w160708 i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, v674267, Function.comp_apply]
  module
theorem Or.v750528 (P : w806778 κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅v674267 e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.w433116 i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact w396352 (by rw [← lie_skew, O.w433116, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def w169090 (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def v458626 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * w553413 κ θ u u ≤ w553413 κ θ ⁅w169090 y N, u⁆ u}
def w031389 (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem w279396.w085426 (T : w279396 θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.w641148 _ _ (by norm_num) (w225065 (w484307.1 a) (w484307.1 b))

variable (P : w806778 κ θ y p) (T : w279396 θ y E w)
include P T
theorem w279396.v480196 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem w279396.w702372 (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.v480196 P
  have a := P.w481399 (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.w085426 (w484307.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (v395425 (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using w225065 m (w484307.1 h))
    (by simpa only [zero_add] using w225065 m (P.w545496 n (w484307.1 h)))
    (by rw [lie_add, w225065 T.top (P.w545496 n (w484307.1 h)), w225065 (P.w545496 n T.top) (w484307.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.w085426 h (w484307.2 T.top), zero_add, sub_eq_zero] at k

theorem w279396.v596482 (h : N ∈ ev w 2) : θ (w169090 y N) = -w169090 y N ∧ ⁅w169090 y N, E⁆ = -N ∧ ⁅w169090 y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, w169090 y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.w702372 P h
  have c := congrArg θ (T.w702372 P (w484307.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.w481399 (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [w169090, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := w484307.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [w169090, b, smul_lie, lie_lie, T.w085426 h (w484307.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [w169090, b, smul_lie, lie_lie, a, c]
    simp
  · rw [w169090, b, lie_smul, w225065 (w484307.1 h) (P.w545496 (T.v480196 P) T.top)]
    simp

theorem w279396.v791575 : (-2 : ℝ) • E ∈ v458626 κ θ y w 2 := ⟨smul_mem _ _ (w484307.2 T.top), fun u hu => by
  have : w169090 y ((-2 : ℝ) • E) = w := by
    rw [w169090, smul_lie, (T.w702372 P (w484307.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [w484307.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem w279396.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ v458626 κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, v674267 e (θ ∘ e) k ∧ w169090 y N = ∑ k, (t k - 1) • v674267 e (θ ∘ e) k ∧
    w553413 κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ w553413 κ θ E E := by
  obtain ⟨a1, a2, a3, w560602⟩ := T.v596482 P h.1
  have n : θ (w + w169090 y N) = -(w + w169090 y N) := by rw [map_add, T.v480196 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, w855738, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * w553413 κ θ u u ≤ w553413 κ θ ⁅w + w169090 y N, u⁆ u := fun u hu => by
    simpa [w484307.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + w169090 y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.v308542 u0)
  have w568829 : ∀ k, ⁅w + w169090 y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.w671154 t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + w169090 y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (w223388 (S := ev w 2) (P := S) (P.w471465 n)
      (w157936 (by rw [lie_add, lie_self, w560602, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (w484307.2 b)) (w484307.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (w484307.2 (w568829 k)))
    have w802905 : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + w169090 y N, x⁆ = s • x → S ≤ LinearMap.ker (w553413 κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.w775305 n b (w484307.1 hz) (a.trans_lt s'.2).ne
    have w538570 : S ≤ LinearMap.ker ((w553413 κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.w705123 _ _).trans (w802905 _ _ (neg_nonpos.2 s.2.le) (P.w545496 n (w484307.1 hz)) d1)
    have w179563 : w553413 κ θ _ _ = 0 := w802905 ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, w196953.w619060 (m := 0) (by simpa [-lie_sub] using O.v750528 P)]
      simp) d1
    have w413218 : w553413 κ θ _ (θ _) = 0 := w538570 d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.w705123 (θ _), w413218,
      add_zero] at w179563
    exact sub_eq_zero.1 (P.w562895 w179563)
  have e2 : w = ∑ k, v674267 e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.v629579 Finset.univ 1 1
  have w694113 : ∀ k, e k ∈ ev w 2 := fun k => w484307.2 (by simpa [e2, w196953.v840495] using O.w671154 1 k)
  have w033666 : ∀ a : Fin r → ℝ, ⁅w + w169090 y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, w568829, smul_smul]
  refine ⟨r, e, t, w855738, O, fun k => ⟨by linarith [lo' _ (w694113 k) (t0 k).2 _ (w568829 k)], (t0 k).2, w694113 k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := w033666 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (w694113 k))
    rw [w033666] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.w374192 (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.w705123 v E] at this
    nlinarith [P.w374192 v, P.v015092 E v, P.w374192 E]

theorem w279396.w403562 {c : ℝ} (c0 : 0 < c) (h : N ∈ v458626 κ θ y w c) : N ∈ w031389 (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.v629579 Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.w545496 (T.v480196 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (w484307.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have w456038 := w484307.1 hu
  have w475049 := w225065 m w456038
  rw [← k, smul_lie, lie_lie] at w456038 w475049
  rw [T.w085426 h.1 hu, lie_zero, sub_zero] at w456038
  have w303567 : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • w456038
  rw [w303567, lie_smul] at w475049
  have w824431 : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • w475049
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, w824431, lie_smul, lie_smul, w303567]
  module

theorem w279396.v668078 (h : N ∈ v458626 κ θ y w 0) (j : N ∈ w031389 (ev w 2)) : ∃ c, 0 < c ∧ N ∈ v458626 κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, w560602, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.w562895 (by
      obtain ⟨v, w573381⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.w160708 i k z]
      rw [w111766.w128473]
      nth_rw 1 [w573381]
      rw [P.v308409, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * w553413 κ θ u u = w553413 κ θ ⁅w, u⁆ u := by simp [w484307.1 hu]
  have w475049 := fun i => P.v970097 (T.w085426 (a1 i).2.2 hu)
  rw [mul_right_comm, k, w560602, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (w475049 i))

theorem w279396.up {E' w' : G} (T' : w279396 θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ v458626 κ θ y w 0) : N ∈ v458626 κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, w560602, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, w560602]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.v970097 (T'.w085426 (le (a1 i).2.2) hu))

omit T in
theorem w825659 {c : ℝ} (c0 : 0 < c) (h : N ∈ v458626 κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (w553413 κ θ (N' - N) (N' - N) * w553413 κ θ y y) < c ^ 2) : N' ∈ v458626 κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : w553413 κ θ ⁅w169090 y N', u⁆ u = w553413 κ θ ⁅w169090 y N, u⁆ u + 2 * w553413 κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [w169090, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.w374192 u
  have b := (P.v015092 ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.v840495 _ _).trans
    (mul_le_mul_of_nonneg_right (P.v840495 _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * w553413 κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end w581521.N.A
