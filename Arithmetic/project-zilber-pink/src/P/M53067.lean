import P.M04123
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure w196953 : Prop where
  (l1 : v804937) (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w475316 : w149117) (w021248 : w363719)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem w678179 : w292559 K (v385319 g r ℚ) = v385319 g r K := w621178 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem w863807 : w292559 K (pp g r ℚ) = pp g r K := w084451 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem w658008 {G : ℕ} {A : v460876 G ℚ} (h : w238469 A) : w238469 (w292559 K A) := by
  have := congrArg (w292559 K) h
  rwa [w683034, w838420, w838420, w796599, w884746] at this
omit [CharZero K] in
theorem w822328 {G : ℕ} {Y : v460876 G K} (h : w238469 Y) (l : K →ₗ[ℚ] ℚ) : w238469 (Y.map l) := by
  have := congrArg (fun M : v460876 G K => M.map l) h
  simp only [← w796599 (K := K), w414085, w978221, w944517, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem w642604.w292559 {c : ℚ} {A : v460876 (g + r) ℚ} (h : w642604 c A) : w642604 (c : K) (w292559 K A) :=
  ⟨w658008 h.1, by rw [← w678179, ← w838420, h.2, w416185]⟩
theorem w642604.w222759 {c : K} {Y : v460876 (g + r) K} (h : w642604 c Y) (l : K →ₗ[ℚ] ℚ) : w642604 (l c) (Y.map l) :=
  ⟨w822328 h.1 l, by rw [← w944517, w678179, h.2, ← w678179, w190640]⟩
end
def v477196 (g r : ℕ) : Lie (g + r) := w249103 (fun A => ∃ c, w642604 c A) ⟨0, w463813⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.w059037 k⟩
theorem w765809 {𝔲 : Sub r} {T : w300491 (g + r)} {A : v460876 (g + r) ℚ} :
    A ∈ w902915 𝔲 T ↔ (∀ b ∈ w240665 𝔲 T, A * b - b * A ∈ w240665 𝔲 T) ∧ w155687 A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr w960584 ⟨fun h => w294847.2
    (LieSubalgebra.lieSpan_le (K := v477196 g r).2 (fun _ h => w294847.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem w971400 {G : ℕ} {𝔩 : Lie G} {Y : v460876 G ℂ} : Y ∈ w228282.v015092 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  w713244 (U := 𝔩.toSubmodule)
theorem w382815 {G : ℕ} {𝔩 : Lie G} {A : v460876 G ℚ} (h : A ∈ 𝔩) : w292559 ℂ A ∈ w228282.v015092 𝔩 := w756336 (U := 𝔩.toSubmodule) h
theorem w121806 {G : ℕ} {𝔩 w431854 : Lie G} (h : 𝔩 ≤ w431854) : w228282.v015092 𝔩 ≤ w228282.v015092 w431854 := Submodule.span_mono (Set.image_mono h)
theorem w267521 {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ w228282.v015092 U, ∀ Z ∈ w228282.v015092 V, Y * Z - Z * Y ∈ w228282.v015092 W :=
  w593714 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem w109350 {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, w155687 A) {Y : v460876 (g + r) ℂ} (hY : Y ∈ w228282.v015092 𝔩) : ∃ c, w642604 c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := w294847.1 (h A hA); exact ⟨_, hc.w292559⟩
  | zero => exact ⟨0, w463813⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem w476779 {A : v460876 (g + r) ℚ} (h : w155687 A) {γ : w467740 (g + r)} (k : w419489 γ) : w155687 (w919917 ℚ γ A) :=
  w294847.2 ((w294847.1 h).imp fun _ h => h.w691908 k)
theorem w203413 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : v708981 (A * B) = v708981 A * v708981 B :=
  Matrix.map_mul (f := ofRealHom)
theorem w199307 {m n : Type} (A B : Matrix m n ℝ) : v708981 (A - B) = v708981 A - v708981 B := by ext; simp [v708981]
theorem w787072 {m n : Type} (A : Matrix m n ℚ) : v708981 (w292559 ℝ A) = w292559 ℂ A := by ext; simp [v708981]
theorem w977371 {G : ℕ} (γ : w467740 G) (A : v460876 G ℝ) : v708981 (w919917 ℝ γ A) = w919917 ℂ γ (v708981 A) := by
  rw [w919917, w203413, w203413, ← w476561 (K := ℝ) γ, ← w476561 (K := ℝ) γ⁻¹, w787072, w787072, w476561, w476561]; rfl

namespace w196953
variable (F : w196953) {T : w300491 (g + r)} {𝔲 : Sub r}
include F
theorem w958473 (h : T ∈ w982834 g r) : w228282.w668408 (w228282.v804134 T) T := ((F.w743280 g r).2.2 T h).1
theorem w731507 (h : T ∈ w982834 g r) {𝔥 : Lie (g + r)} (k : w779923 T ∈ w228282.v015092 𝔥) : w228282.v804134 T ≤ 𝔥 := ((F.w743280 g r).2.2 T h).2.1 𝔥 k
theorem w676723 (h : T ∈ w982834 g r) (u : w886607 𝔲) : w228282.w668408 (w240665 𝔲 T) T := (((F.w743280 g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem w831843 {𝔥 : Lie (g + r)} (h : w228282.w668408 𝔥 T) : w228282.w496948 𝔥 T := (((F.w743280 g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem w842896 (h : T ∈ w982834 g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, w155687 A) : w228282.w496948 𝔩 T ↔ w228282.v804134 T ≤ 𝔩.normalizer :=
  ((F.w743280 g r).2.2 T h).2.2.2.1 𝔩 k
theorem w945403 (h : T ∈ w982834 g r) : w642604 (-I) (w779923 T) :=
  ⟨(w109350 (F.w958473 h).2.1 (F.w958473 h).2.2).choose_spec.1, w329511.1 (((F.w258653 g r T h).2.1 _).2 rfl).2.2⟩
theorem w632412 (h : T ∈ w982834 g r) : w779923 T * w779923 T = -1 := by
  have d := (F.w258653 g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold w779923
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) w676138 T * D * nonsing_inv_mul _ d * D * (w676138 T)⁻¹ + w676138 T * e * (w676138 T)⁻¹
    - mul_nonsing_inv _ d
theorem w913491 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w228282.w772616 g r R) (S : w599178 r R) : w769232 (v602622 c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem w719554 (h : T ∈ w982834 g r) : w769232 (w779923 T) = v708981 (w040329 (v918804 T)) := by rw [(F.w258653 g r T h).2.2.1, F.w913491]
theorem w837989 {γ : w467740 (g + r)} (k : w419489 γ) : v879467 (v886128 γ.1) := ((F.w066881 g r).2.2.1 γ k).1
theorem w411693 {G : ℕ} (γ : v460876 G ℤ) (τ : w300491 G) : v089970 γ τ = w913766 (v886128 γ) τ := (F.w079641 G).1 γ τ
theorem w280848 (h : T ∈ w982834 g r) {γ : w467740 (g + r)} (k : w419489 γ) :
    v089970 γ.1 T ∈ w982834 g r ∧ w779923 (v089970 γ.1 T) = w919917 ℂ γ (w779923 T) := by
  obtain ⟨a, b, -⟩ := (F.w258653 g r T h).2.2.2 _ (F.w837989 k)
  rw [F.w411693, b, show w228282.toC (v886128 γ.1) = w154094 ℂ γ from w476561 γ, w155566]
  exact ⟨a, rfl⟩
theorem w402439 (h : T ∈ w982834 g r) {γ δ : w467740 (g + r)} (k : w419489 γ) (k' : w419489 δ) :
    v089970 (γ * δ).1 T = v089970 γ.1 (v089970 δ.1 T) := by
  rw [F.w411693, F.w411693, F.w411693, Submonoid.coe_mul, w527224.G.w231131]
  exact ((F.w258653 g r T h).2.2.2 _ (F.w837989 k')).2.2 _ (F.w837989 k)
theorem w226997 (h : T ∈ w982834 g r) {γ : w467740 (g + r)} (k : w419489 γ) : v089970 (γ⁻¹).1 (v089970 γ.1 T) = T := by
  rw [← F.w402439 h (w208700 k) k, inv_mul_cancel, w527224.G.v834731 F.w079641]
theorem w628050 (h : T ∈ w982834 g r) {γ : w467740 (g + r)} (k : w419489 γ) {γ₀ : w467740 g} (e : γ₀.1 = w769232 γ.1) :
    v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) := by
  obtain ⟨a, b⟩ := F.w280848 h k
  obtain ⟨c, d⟩ := w982188 F.w079641 γ₀ (τ := v918804 T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change v708981 (w040329 (v918804 _)) = v708981 _
  rw [← F.w719554 a, b, w165835 (F.w945403 h) k e, F.w719554 h, d, w977371]
theorem w375688 : ContinuousOn w779923 (w982834 g r) := fun T h => by
  have c1 : Continuous (w073643 : w300491 (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (w676138 : w300491 (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [w676138] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [w676138] using continuous_const
  have e : (fun T : w300491 (g + r) => (w676138 T)⁻¹) = fun T => ((w676138 T).det)⁻¹ • (w676138 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have w915672 : ContinuousAt (fun T : w300491 (g + r) => (w676138 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.w258653 g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul w915672).continuousWithinAt
theorem w082227 {R : Type} [Field R] {c : R} {A : v460876 (g + r) R} (h : w642604 c A) :
    ∃ (v : w228282.w772616 g r R) (S : w599178 r R), w238469 (w769232 A) ∧ S.IsSymm ∧ A = v602622 (-c) (w769232 A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact w329511.2 h.2⟩
  have : w769232 A = a := by rw [h3, F.w913491]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem w474558 {R : Type} [Field R] (c c' : R) {a a' : v460876 g R} (v v' : w228282.w772616 g r R) (S S' : w599178 r R) (h : w238469 a)
    (h' : w238469 a') : v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S =
      v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem w882443 {A u : v460876 (g + r) ℚ} (h : w155687 A) (hu : u ∈ v482476 g 𝔲) : A * u - u * A ∈ v482476 g 𝔲 := by
  obtain ⟨c, h⟩ := w294847.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.w082227 h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.w474558 _ _ _ _ _ _ h1 w770359]
  simp [w601501]
theorem w625678 (h : T ∈ w982834 g r) (u : w886607 𝔲) : w240665 𝔲 T ≤ w902915 𝔲 T := fun A hA =>
  w765809.2 ⟨fun _ hb => w922871 hA hb, (F.w676723 h u).2.1 A hA⟩
theorem w532563 (h : T ∈ w982834 g r) (u : w886607 𝔲) : w228282.w668408 (w902915 𝔲 T) T :=
  ⟨h, fun _ hA => (w765809.1 hA).2, w121806 (F.w625678 h u) (F.w676723 h u).2.2⟩
theorem w860246 (h : T ∈ w982834 g r) (u : w886607 𝔲) {Y : v460876 (g + r) ℂ} (k : Y ∈ w228282.v015092 (w902915 𝔲 T)) :
    Y * w779923 T - w779923 T * Y ∈ w228282.v015092 (w240665 𝔲 T) := w267521 (fun _ hA => (w765809.1 hA).1) Y k _ (F.w676723 h u).2.2
theorem w668955 (h : T ∈ w982834 g r) (u : w886607 𝔲) {A : v460876 (g + r) ℚ} (hA : w155687 A)
    (k : w292559 ℂ A * w779923 T - w779923 T * w292559 ℂ A ∈ w228282.v015092 (w902915 𝔲 T)) : A ∈ w902915 𝔲 T := by
  have w475049 := F.w860246 h u (w121806 (F.w625678 h u) (F.w860246 h u k))
  have w303567 : w292559 ℂ A * w779923 T - w779923 T * w292559 ℂ A ∈ w228282.v015092 (w240665 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem w475049 using 1
    have s := F.w632412 h
    generalize w779923 T = j at *
    generalize w292559 ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : w240665 𝔲 T ≤ v512875 A (w240665 𝔲 T) := sup_le (F.w731507 h (w110118 (F.w676723 h u).2.2 w303567)) fun x hx =>
    ⟨(le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 T) hx, (le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 T) (F.w882443 hA hx)⟩
  exact w765809.2 ⟨fun b hb => (this hb).2, hA⟩
theorem w831031 (h : T ∈ w982834 g r) (u : w886607 𝔲) {A : v460876 (g + r) ℚ} (hA : w155687 A) (k : A ∈ (w902915 𝔲 T).normalizer) :
    A ∈ w902915 𝔲 T := F.w668955 h u hA (w267521 (fun _ hA => w960584.1 hA) _ (w382815 k) _ (F.w532563 h u).2.2)
theorem w816948 (h : T ∈ w982834 g r) (u : w886607 𝔲) : w228282.v460018 (w902915 𝔲 T) T ⊆ w228282.v460018 (w240665 𝔲 T) T := by
  refine ((F.w475316 g r _ T (F.w831843 (F.w532563 h u))).2.2.2.1 _ (F.w831843 (F.w676723 h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.w625678 h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : w779923 T * w073643 T = I • w073643 T := (((F.w258653 g r T h).2.1 _).2 rfl).1
  have e : w805591 T = (w073643 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [w073643, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [w805591]
  have r2 : w805591 T * w779923 T = -(I • w805591 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.w945403 h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : v460876 (g + r) ℂ →ₗ[ℂ] w300491 (g + r) :=
    ⟨⟨fun Y => w805591 T * Y * w073643 T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : w805591 T * (w292559 ℂ A * w779923 T - w779923 T * w292559 ℂ A) * w073643 T ∈ w481299 (w240665 𝔲 T) T :=
    w983115 (U := (w240665 𝔲 T).toSubmodule) f (w481299 (w240665 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.w860246 h u (w382815 hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (w779923 T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (w779923 T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem w905032 (h : T ∈ w982834 g r) {γ : w467740 (g + r)} (k : w419489 γ) : w810138.w773707 (v886128 γ.1) (w240665 𝔲 T) (w240665 𝔲 (v089970 γ.1 T)) := by
  rw [F.w411693]; exact (F.w399601 g r _ (F.w837989 k)).2.2.1 𝔲 T h
theorem w980762 (h : T ∈ w982834 g r) {γ : w467740 (g + r)} (k : w419489 γ) : w810138.w773707 (v886128 γ.1) (w902915 𝔲 T) (w902915 𝔲 (v089970 γ.1 T)) := by
  have c := w998303 (F.w905032 (𝔲 := 𝔲) h k)
  refine w237743 fun A => ?_
  rw [w765809, w765809]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, w476779 b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (w919917 ℚ γ⁻¹ x) ((c _).2 (by rwa [w571660])))
    rwa [w053835, w571660] at this
  · rw [c, w053835]; exact a _ ((c x).1 hx)
  · have := w476779 b (w208700 k)
    rwa [w195912] at this
theorem w100141 (h : T ∈ w982834 g r) : ∃ w ∈ w228282.v804134 T, w642604 (-1) w ∧ w769232 w = 0 := by
  obtain ⟨l, hl⟩ := w426307 ℝ
  refine ⟨_, w971400.1 (F.w958473 h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.w945403 h).w222759 (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (w769232 (w779923 T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : v460876 g ℚ)
    rw [F.w719554 h]; ext; simp [v708981]
end w196953

end w228282.w642562.G
