import P.M28939
import P.M72275
import P.M32967

set_option autoImplicit false
noncomputable section
namespace w056784.w675311
open Matrix Complex MvPolynomial Filter Topology
open w810138 w228282 w810138.w645496.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := v460876 g ℝ × w772616 g r ℝ × w599178 r ℝ
def v667774 (w : W g r) (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ w527443 w.1 (v918804 T) ∧ w340883 T = w.2.1 ∧ w833695 T = v708981 w.2.2
abbrev w421579 (G : ℕ) := Unit ⊕ v297605 G
def v152324 {G : ℕ} (x : w421579 G → ℂ) : w300491 G := of fun i j => x (.inr (i, j))
def w273579 (w u : W g r) (d : ℂ) (T : w300491 (g + r)) : Prop :=
  (w805591 0 + -(v918804 T * fromCols (0 : w300491 g) (1 : w300491 g))) * (v708981 w.1 + d • v708981 u.1) * (w073643 0 + fromRows (1 : w300491 g) (0 : w300491 g) * v918804 T) = (0 : w300491 g) ∧ Tᵀ = T ∧
    w476996 T = (w805591 0 + -(v918804 T * fromCols (0 : w300491 g) (1 : w300491 g))) * (v708981 w.2.1 + d • v708981 u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((v708981 w.2.1.toRows₂ + d • v708981 u.2.1.toRows₂)ᵀ * w476996 T +
      (w476996 T)ᵀ * (v708981 w.2.1.toRows₂ + d • v708981 u.2.1.toRows₂)) = v708981 w.2.2 + d • v708981 u.2.2

theorem w624527 (w u : W g r) : v468098 3 {x | w273579 w u (x (.inl ())) (v152324 x)} := by
  have a : v499387 1 fun x => v918804 (v152324 (G := g + r) x) := v499387.v910903 _
  have b : v499387 1 fun x => w476996 (v152324 (G := g + r) x) := v499387.v910903 _
  have c : v499387 1 fun x => v152324 (G := g + r) x := v499387.v910903 _
  have e : v499387 1 fun x => (v152324 (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := v499387.v910903 _
  have l := (v499387.const (w805591 0)).add (a.mul (v499387.const (k := 0) (fromCols (0 : w300491 g) (1 : w300491 g)))).v480196
  exact (((l.mul (v499387.v957874 _ _ _)).mul ((v499387.const _).add ((v499387.const (k := 0) _).mul a))).v036057 (v499387.const _)).v873474
    ((c.v159054.mono.v036057 c.mono).v873474 ((b.mono.v036057 (l.mul (v499387.v957874 _ _ _)).mono).v873474 ((e.mono.add
      ((((v499387.v957874 _ _ _).v159054.mul b).add (b.v159054.mul (v499387.v957874 _ _ _))).smul _).mono).v036057 (v499387.v957874 _ _ _).mono)))

theorem w228303 (h1 : v804937) (w166225 : w907858) (w u : W g r) (s : ℝ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    w273579 w u s T ↔ v667774 (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), v708981 A + (s : ℂ) • v708981 B = v708981 (A + s • B) := fun A B => by
    ext; simp [v708981]
  have w802905 : w805591 0 + -(v918804 T * fromCols (0 : w300491 g) (1 : w300491 g)) = w805591 (v918804 T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [w805591]
  have w538570 : w073643 0 + fromRows (1 : w300491 g) (0 : w300491 g) * v918804 T = w073643 (v918804 T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [w073643]
  have z : ∀ (τ : w300491 g) (v : w772616 g r ℝ) S, w476996 (v749107 τ v S) = w805591 τ * v708981 v := fun τ v S => by ext; simp [w476996, v749107]
  have k : ∀ v, w476996 T = w805591 (v918804 T) * v708981 v ↔ w340883 T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (w166225 g r).2.1 (v918804 T) hT.2 v 0 isSymm_zero
    rw [← b, w340883, w340883, a, z, h], fun h => by rw [← h, ← z _ _ (w833695 T), ((w166225 g r).1 T hT).1]⟩
  rw [w273579, w802905, w538570, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (w539043 h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(w539043 h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [w833695, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [w833695, h.2.2.1] at this

theorem w573579 (p q : w772616 g r ℝ) : (w601501 p q).IsSymm := by
  simp only [w601501, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem w667225 (h1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {a c : ℝ} (q : ∀ i k, |w814766 τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (w613553 g) * a ≤ c) : w654877 c⁻¹ (w814766 τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (w509256 h1 h (fun i k => w604729 τ ▸ (w449225 q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem w784481 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) (hs : (w814766 (v089970 γ.1 τ)).IsSymm) :
    w814766 τ * w163463 γ⁻¹.1 = (w814766 (v089970 γ.1 τ) * w163463 γ.1)ᵀ := by
  have w399631 : (w163463 γ.1)ᵀ * J (Fin g) ℝ * w163463 γ.1 = J (Fin g) ℝ := by
    have := congrArg w163463 (SymplecticGroup.mem_iff'.1 γ.2)
    rw [w798397, w798397, ← w351777 (J _ _), w851439, w454808] at this
    exact this
  rw [transpose_mul, hs.eq, w814766, w814766, w982188 h2 γ h]
  linear_combination (norm := noncomm_ring) w399631 * w040329 τ * w163463 γ⁻¹.1
theorem w255711 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (w449225 (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : w645496.Frame) (w079641 : w867821) (w166225 : w907858)
include f w166225

theorem w672237 {γ : w467740 (g + r)} {γ₀ : w467740 g} {b c} (hc : c.IsSymm) (e : v886128 γ.1 = v453658 (v886128 γ₀.1) b c) {T : w300491 (g + r)}
    (hT : T ∈ w982834 g r) : v089970 γ.1 T ∈ w982834 g r ∧ v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) ∧
      w340883 (v089970 γ.1 T) = w163463 γ₀.1 * w340883 T + w343542 b ∧
      w833695 (v089970 γ.1 T) = w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w163463 γ₀.1 * w340883 T)) := by
  obtain ⟨a1, a2, -⟩ := (w166225 g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((w166225 g r).2.1 _ hT.2 (w340883 T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = v918804 T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, w351777] at this
  rw [this]
  refine ((w166225 g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact w573579 _ _

include w079641
omit f w166225 in
theorem w077119 {γ : w467740 (g + r)} (h : w419489 γ) {γ₀ b c} (e : v886128 γ.1 = v453658 γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((w079641 g r).1 ℚ).1 _).1 ((w079641 g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : w467740 (g + r)} (h : w419489 γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ w982834 g r,
    v667774 (w' + s • u') (v089970 γ.1 T) ↔ v667774 (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (w079641 g r).2.2.1 γ h
  have hc := w077119 w079641 h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(w163463 γ₀.1 * w.1 * w163463 γ₀⁻¹.1, w163463 γ₀.1 * w.2.1 + w343542 b, w.2.2 + (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b)
    (w163463 γ₀.1 * w.2.1))), (w163463 γ₀.1 * u.1 * w163463 γ₀⁻¹.1, w163463 γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • w601501 (w343542 b)
    (w163463 γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, w560602⟩ := w672237 f w166225 hc e hT
  have w674330 := w009280 γ₀
  have w531508 : w040329 (v918804 (v089970 γ.1 T)) = _ := a2 ▸ w982188 f.hL2 γ₀ hT.2
  generalize w163463 γ₀.1 = A, w163463 γ₀⁻¹.1 = A' at *
  have e1 : w340883 (v089970 γ.1 T) = A * w.2.1 + w343542 b + s • (A * u.2.1) ↔ w340883 T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, w674330] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ w040329 (v918804 T) * (_ + s • _) = (_ + s • _) * w040329 (v918804 T)
    rw [w531508, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * w040329 (v918804 T) * A' * _ = _ * (A * w040329 (v918804 T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * w674330 * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ w674330).mul_left_inj, (IsUnit.of_mul_eq_one_right _ w674330).mul_right_inj]
  · rw [w560602, h, ← add_left_inj (v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (A * (w.2.1 + s • u.2.1)))) (b := w833695 T)]
    refine Eq.congr_right ?_
    ext
    simp [v708981, w601501, Matrix.mul_add, Matrix.add_mul]
    ring

theorem v738330 {M R : ℕ} (G : w299695.w767388 g M R) (hr : r ≤ R) : ∃ Γ : Finset (w467740 (g + r)), Γ.card ≤ w299695.E 12 R ∧
    ∀ T ∈ w982834 g r, (w814766 (v918804 T)).trace ≤ R → (∀ i j, |w340883 T i j| ≤ R) → (∀ i j, |(w833695 T i j).re| ≤ R) →
      ∃ γ ∈ Γ, w419489 γ ∧ w334230 (v089970 γ.1 T) := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, hcR, -⟩ := w299695.w222199 G
  obtain ⟨c', w704652, c1, w886459⟩ := w614009 g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < w299695.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, w113818, w407511⟩ := w597324 (κ := w613553 g) f.w578794 (inv_pos.2 p2) (hR.E 2) (w299695.up (w299695.w938564 hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))) (inv_inv _).le
  rw [w299695.w579519] at w113818
  obtain ⟨Γ, S1, w649985⟩ := v655071 (w299695.E 10 R) (fun (d : w613553 g × w613553 g ⊕ w613553 g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : w467740 (g + r)) =>
    v886128 γ.1 = v453658 (v886128 (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (w423111 (a.trans b.symm))
  have io := w299695.w079476 hR hκ
  have w669257 := w299695.w633640 0 R
  refine ⟨Γ, S1.trans (w299695.v791119 (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := w299695.w718892 11 hκ; have := w299695.w718892 11 hr; have := w299695.up (k := 11) (le_refl (w299695.E 10 R)); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)), fun T hT t1 t2 w823203 => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, w419489 γ ∧ w334230 (v089970 γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (w079641 g r).2.2.2 γ₀ (-(w163463 γ₀.1 * w340883 T).map Int.floor) ((w833695 T).map re + (2 : ℝ)⁻¹ • w601501
      (w343542 ((-(w163463 γ₀.1 * w340883 T).map Int.floor).map Int.cast)) (w163463 γ₀.1 * w340883 T)) ((((w166225 g r).1 T hT).2.1.map _).add
      ((w573579 _ _).smul _))
    obtain ⟨a1, a2, a3, w560602⟩ := w672237 f w166225 (w077119 w079641 hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize w163463 γ₀.1 * w340883 T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [w560602]
      exact congrArg abs ((add_assoc (w833695 T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (w079641 g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, w560602⟩ := w672237 f w166225 (w077119 w079641 hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.w831488 g).1 (v918804 T) hT.2
  have w087246 := fun i k => (w701199 q.posSemidef i k).trans t1
  have w293067 : v354052 c (v089970 γ₀.1 (v918804 T)) := w382967 ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have w747348 : ∀ i k, |w163463 γ₀.1 i k| ≤ w299695.E 8 R := fun i k => (w407511 (w814766 (v918804 T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (w613553 g) + 1) (w667225 f.w831488 hT.2 w087246 p2 (w299695.w003310 2 le_rfl) (w299695.w117147 (k := 1) hR (by
      have := w299695.up (k := 1) w669257; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
    ((f.w578794 _ Unit _ _ _ c1 (w886459 _ w293067).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 w704652)) (by positivity)
    (w784481 f.hL2 γ₀ hT.2 (w886459 _ w293067).1.1) (by rw [w009280, trace_one]; linarith) i k).trans
    (w299695.w839805 (k := 7) hR (w299695.w956890 w113818) (by positivity) (by have := w299695.up (k := 7) io; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  have w583709 := w954770 w747348 t2
  have w308802 := le_refl (w299695.E 8 R)
  have w462446 : ∀ i k, |w343542 (b.map Int.cast) i k| ≤ w299695.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (w583709 i k))).trans (w299695.w117147 (k := 8) hR (by have := w299695.up (k := 8) io; have := w299695.up (k := 8) w669257; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  have w521249 := w255711 (g := g)
  refine ⟨γ, w649985 (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact w299695.w956890 (w747348 p.1 p.2)
  · exact w299695.w956890 ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (w462446 p.1 p.2))
  have w810668 := (abs_sub _ _).trans (add_le_add (w954770 (w954770 (A := (w163463 γ₀.1 * w340883 T)ᵀ) (fun i k => w583709 k i) w521249) w462446 i k)
    (w954770 (w954770 (A := (w343542 (b.map Int.cast))ᵀ) (fun i k => w462446 k i) w521249) w583709 i k))
  have w623347 : (x i k : ℝ) = 2 * (w833695 (v089970 γ.1 T) i k).re - 2 * (w833695 T i k).re - w601501 (w343542 (b.map Int.cast)) (w163463 γ₀.1 * w340883 T) i k := by
    rw [w560602]
    generalize w601501 (w343542 (b.map Int.cast)) (w163463 γ₀.1 * w340883 T) = y
    show _ = 2 * ((w833695 T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs w623347).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ w810668)).trans
    (w299695.w117147 (k := 9) hR (by have := le_refl (w299695.E 9 R); have := w299695.up (k := 9) io; have := w299695.up (k := 9) w669257; have := w299695.up (k := 9) w308802; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (w823203 i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end w056784.w675311
