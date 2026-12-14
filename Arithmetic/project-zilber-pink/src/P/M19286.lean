import P.M64687
import P.M95580

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 v481252)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w445497 (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, w869835 c T → w228282.w668408 𝔥 T → w117227 𝔥 N →
  ∃ h : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    w228282.v015092 𝔥 = Submodule.span ℂ (Set.range fun k => w228282.toC (v886128 (h k)))
def w894577 (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, v354052 c τ → w810138.w496948 𝔥 τ → v970510 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → w591806 𝔥.toSubmodule X → ∃ N v, v547096 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def w849837 (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem w035924 {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem w873858 (w924829 : w311857) {𝔩 : Lie g} {τ : w300491 g} (n : w810138.w496948 𝔩 τ) {y : v460876 g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  w337954 (K := ℝ) (((w924829 g 𝔩 τ n).2.1 (w292559 ℝ y) (w756336 (U := 𝔩.toSubmodule) hy) fun Z w512847 => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (w292559 ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (w292559 ℝ y * w292559 ℝ A).trace = 0
      rw [← w838420, w062407, h A a, Rat.cast_zero]) w512847).trans w884746.symm)
theorem w370956 {𝔩 : Lie (g + r)} {N : ℕ} (s : w591806 𝔩.toSubmodule N) : w117227 𝔩 N := ⟨1, w893815, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (w903492 A).symm)))⟩
def w584435 (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, w155687 A) : Lie g := w249103 (fun a => ∃ A ∈ 𝔮, w769232 A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := w294847.1 (h A a)
    obtain ⟨_, y⟩ := w294847.1 (h B b)
    exact ⟨A * B - B * A, w922871 a b, by rw [w392626, w987482 x y, w987482 y x]⟩)
theorem w196953.w200577 (F : w196953) {𝔮 : Lie (g + r)} {T : w300491 (g + r)} (a : w228282.w668408 𝔮 T) : w810138.w668408 (w584435 𝔮 a.2.1) (v918804 T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := w294847.1 (a.2.1 A h)
    exact (F.w082227 x).choose_spec.choose_spec.1, (w085446 (U := (w584435 𝔮 a.2.1).toSubmodule)).1 (w713244.2 fun l =>
      ⟨_, w971400.1 a.2.2 l, by rw [← F.w719554 a.1]; rfl⟩)⟩
theorem w196953.w196272 (F : w196953) {𝒯 : Set (Bool → w300491 (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ w982834 g r) {b} (hb : ∀ j, b j ∈ w982834 g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, w155687 A) (ad : ∀ T ∈ 𝒯, w228282.w668408 𝔮 (v381367 T)) : w228282.w668408 𝔮 (v381367 b) := by
  have c1 : Continuous (v388347 : (Bool → v460876 (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → w300491 (g + r)) j => w779923 (T j)) {τ | ∀ j, τ j ∈ w982834 g r} := continuousOn_pi.2 fun j =>
    F.w375688.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.w750750 hb).1, p, (F.w750750 hb).2 ▸ (w228282.v015092 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.w750750 (h T hT)).2] at this

theorem w110125 (F : w196953) (w924829 : w311857) (w485162 : w814132) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : w445497 g r c N X) (h2 : w894577 g c X X₁)
    (h3 : w849837 (w613553 (g + r) × w613553 (g + r)) (Fintype.card (w613553 g × w613553 g) * (X₁ * X) + X₁ * X) X₃) {a β : w300491 (g + r)}
    (ha : a ∈ w982834 g r) (w093127 : w869835 c β) (ad : w228282.w668408 (w902915 ⊥ a) β) (sz : w117227 (w902915 ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ w240665 ⊥ a ∧
      w902915 ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, w228282.w668408 (w902915 ⊥ a) T → w779923 T - w779923 β ∈ w228282.v015092 𝔠) ∧
      w591806 𝔠.toSubmodule (Fintype.card (w613553 (g + r) × w613553 (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β w093127 ad sz
  have hq : ∀ k, v886128 (h k) ∈ w902915 ⊥ a := fun k => w230034 (K := ℂ) (U := (w902915 ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ w902915 ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • v886128 (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (w230034 (K := ℂ) ((Submodule.span_le (p := w821985 ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact w756336 (Submodule.subset_span ⟨k, rfl⟩)) (e.le (w382815 hA))))
  have pb := F.w200577 ad
  obtain ⟨𝔩, le, w109547, w, nz⟩ := (w485162 g _ _).1 (w405687 pb)
  have w909964 : ∀ T, w228282.w668408 (w902915 ⊥ a) T → v918804 T ∈ w810138.v460018 𝔩 (v918804 β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.w200577 k).2.2 pb.2.2⟩
  have am := F.w676723 ha w643279
  have pm := F.w200577 am
  have lm : 𝔩 ≤ w584435 _ am.2.1 := (((w485162 g 𝔩 _).2 w109547).1 _ (w909964 a (F.w532563 ha w643279))).2 _ fun Y hY =>
    w363900 ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (w001658 (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := w294847.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := w294847.1 (am.2.1 B b)
      exact ⟨_, (w765809.1 a').1 B b, by rw [w392626, w987482 x y, w987482 y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ w093127.2.1 (w405687 pb) w109547 le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show w769232 (∑ k, x k • v886128 (h k)) = ∑ k, x k • v886128 (w769232 (h k)) from map_sum (w305029 ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, w769232 (h k), fun i j => hb k _ _, rfl⟩))
  have w059037 : ∀ A ∈ w902915 ⊥ a, ∀ B ∈ w902915 ⊥ a, w769232 (A * B - B * A) = w769232 A * w769232 B - w769232 B * w769232 A := fun A x B y => by
    obtain ⟨_, x⟩ := w294847.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := w294847.1 (ad.2.1 B y)
    rw [w392626, w987482 x y, w987482 y x]
  refine ⟨w249103 (fun A => A ∈ w902915 ⊥ a ∧ w769232 A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨w922871 x.1 y.1, w059037 A x.1 B y.1 ▸ w922871 x.2 y.2⟩, fun A hA => ?_, fun A x => w960584.2 fun B y =>
      ⟨w922871 x y.1, w059037 A x B y.1 ▸ w960584.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => w971400.2 fun l =>
      ⟨w971400.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, w780697⟩ := F.w100141 ha
    have u0 : u ∈ w240665 ⊥ a := le_sup_left (b := v482476 g ⊥) u0
    have d := sub_mem hA.1 (F.w625678 ha w643279 b)
    obtain ⟨t, x⟩ := w294847.1 (ad.2.1 _ d)
    have y : w642604 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := w230034 (U := (w240665 ⊥ a).toSubmodule) (w619282 u0 u1 w780697 (by simpa using y.w292559 (K := ℂ)) (by
      change w292559 ℂ (w769232 A - w769232 B + t • w769232 u) = 0
      rw [e, w780697, sub_self, smul_zero, add_zero, w884746]) (by
      rw [← w838420, ← w838420, ← w230349]
      exact w382815 ((w765809.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.w625678 ha w643279 u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ w240665 ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := w713244.1 ((w085446 (U := 𝔩.toSubmodule)).2 (w909964 T k).2) l
    rwa [w199307, ← F.w719554 k.1, ← F.w719554 ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : w613553 g × w613553 g), ∑ k, ((v987712 v (w769232 (h k)) - (n : ℤ) • w769232 (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • v886128 (v987712 v (w769232 (h k))) - (n : ℚ) • w769232 (∑ k, x k • v886128 (h k))) p.1 p.2 := fun x p => by
    rw [show w769232 (∑ k, x k • v886128 (h k)) = ∑ k, x k • v886128 (w769232 (h k)) from map_sum (w305029 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v886128, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have w222759 : ∀ x : _ → ℚ, ∑ k, x k • v886128 (v987712 v (w769232 (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : w613553 g × w613553 g) k => (v987712 v (w769232 (h k)) - (n : ℤ) • w769232 (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, w617143, w020316, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => w035924 w617143 fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • v886128 (v987712 v (w769232 (h k))) - (n : ℚ) • w769232 (∑ k, (z k : ℚ) • v886128 (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast w020316 (i, j))
      exact sub_eq_zero.1 this ▸ w222759 _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, v886128, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (w035924 (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, w873858 w924829 w109547.1 (sub_mem (w222759 x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show w769232 (∑ k, x k • v886128 (h k)) = ∑ k, x k • v886128 (w769232 (h k)) from map_sum (w305029 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem w273497 {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem w702829 {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : w591806 S X) (hW : w591806 W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      w591806 U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, w780697, w991243⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [w512847, w512847]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [w512847] at hu ⊢
    refine w273497 ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨w780697 _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (w035924 (fun t => a' p t) fun t => b' t q) (w035924 (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have w579066 : W ≤ Z 0 := hW.trans (by
    rw [w512847, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, w630743, w367541⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, w780697, w991243, ?_⟩
  rw [w591806, ← hβ, ← w512847]
  exact (w991243 (Z j) (w579066.trans (mono j.zero_le)) fun y hy u hu => w367541 (st j y hy u hu)).trans (mono w630743)

def w236842 (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (w613553 G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (w613553 G) ^ 2 * (2 * (X₃ * X))
section
variable (F : w196953) (w924829 : w311857) (w485162 : w814132) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ))
  (h1 : w445497 (g + g) (r + r) c Y X) (h2 : w894577 (g + g) c X X₁) (h3 : w849837 (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r)))
    (Fintype.card (w613553 (g + g) × w613553 (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F w924829 w485162 h1 h2 h3
theorem w019332 {b : w300491 (g + r)} (w093127 : w869835 c b) {a : Bool → w300491 (g + r)} (ha : ∀ j, a j ∈ w982834 g r) (sz : w117227 (w902915 ⊥ (v381367 a)) Y)
    (ad : w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 fun _ => b)) {𝔞 : Lie (g + r)} (w173738 : w228282.w496948 𝔞 (a true))
    (x1 : w779923 (a true) - w779923 (a false) ∈ w228282.v015092 𝔞) : ∃ 𝔫, w309457 (w902915 ⊥ (v381367 a)) 1 𝔫 ∧ w591806 𝔫.toSubmodule
      (w236842 (g + r) X (Fintype.card (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have w845128 := F.w750750 ha
  obtain ⟨𝔠, c1, c2, w915672, w905775⟩ := w110125 F w924829 w485162 h1 h2 h3 w845128.1 (((F.w021248 g r g r).1 b b).2.1 c w093127 w093127) ad sz
  rw [← mul_assoc] at w905775
  generalize Fintype.card (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r))) * X₃ = Z at w905775 ⊢
  have cf : 𝔠 ≤ v892529 1 𝔞 := c1.trans (sup_le (F.w731507 w845128.1 (w845128.2 ▸ w011677.2 ⟨w121806 ((F.w842896 w173738.1 w173738.2.1).1 w173738)
    (F.w958473 w173738.1).2.2, by rwa [w903492]⟩)) (w163321 _))
  have w794211 : ∀ A ∈ 𝔠, ∃ t, w642604 t A := fun A h => w294847.1 ((F.w676723 w845128.1 w643279).2.1 A (c1 h))
  have sp : ∀ (φ : v460876 ((g + g) + (r + r)) ℚ →ₗ[ℚ] v460876 (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : v460876 _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : v460876 _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ v886128 B' = φ (v886128 B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : v460876 _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (w905775.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : v460876 ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : v460876 (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ v886128 B' = w264941 s s (v886128 B) := fun s B h =>
    ⟨w582664 s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, w780697, w991243, u4⟩ := w702829 (S := 𝔠.toSubmodule.map (w264941 true true) ⊔ 𝔠.toSubmodule.map (w264941 false false))
    (W := 𝔠.toSubmodule.map (w264941 true true - w264941 false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨w582664 true true B - w582664 false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have w763186 : ∀ s, ∀ A ∈ 𝔠, w582664 s s A ∈ 𝔠.toSubmodule.map (w264941 true true) ⊔ 𝔠.toSubmodule.map (w264941 false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (v460876 (g + r) ℚ), (∀ A ∈ 𝔠, w582664 true true A - w582664 false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, w582664 s s A * u - u * w582664 s s A ∈ V) → U ≤ V := fun V p q => w991243 V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := w249103 (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have w114542 : ∀ s, ∀ A ∈ 𝔠, w582664 s s A ∈ 𝔑 := fun s A h => w780697 _ (w763186 s A h)
  have w026967 : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (w114542 _ A h) (w114542 _ A h)) fun s A h u hu => w922871 (w114542 s A h) hu
  have w030069 : U ≤ (v138830 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [w903492] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := w794211 A h
      simpa using (x.w582664 true).v121055 (x.w582664 false)⟩) fun s A h u hu => ⟨w960584.1 (by
      cases s
      · simpa only [w903492, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((w794211 A h).choose_spec.w582664 s).w059037 hu.2⟩
  refine ⟨w249103 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => w026967 p y q,
    ⟨fun A h => (w030069 h).2, fun T h k => ?_⟩, u4, fun A h => (w030069 h).1⟩
  have w841755 := F.w750750 (T := fun _ => b) fun _ => w093127.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, w582664 s s A = (w779923 (T s)).map l - (w779923 b).map l := fun l =>
    ⟨_, w971400.1 (w915672 _ k) l, fun s => by
      rw [(F.w750750 h).2, w841755.2, w862172, w212386 _ (map_zero l), w212386 _ (map_zero l), w403713, w071019, w071019, if_pos rfl, if_pos rfl]⟩
  refine ⟨w971400.2 fun l => w960584.2 ?_, w971400.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := w960584.1 (c2 (w971400.1 ad.2.2 l))
    rw [w841755.2, w212386 _ (map_zero l)] at j
    generalize (w779923 b).map l = y at e j
    have w555825 : ∀ s, ∀ A, w582664 s s (v388347 (fun _ => y) * A - A * v388347 fun _ => y) = y * w582664 s s A - w582664 s s A * y := fun s A => by
      rw [w403713, w796968, w670100]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : w582664 true true _ - w582664 false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [w555825, w555825] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨w114542 s A h u hu.1, by
        have := add_mem (w114542 s _ (j A h) u hu.1) (w114542 s A h (y * u - u * y) hu.2)
        rw [w555825] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (w114542 true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : w582664 true true A - w582664 false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← w862172, ← w903492 (w779923 (T false))] at this
include red
theorem w404574 {κ : w467740 (g + r)} (hκ : w419489 κ) {b : w300491 (g + r)} (hb : b ∈ w982834 g r) {a : Bool → w300491 (g + r)}
    (ha : ∀ j, a j ∈ w982834 g r) (sz : w117227 (w902915 ⊥ (v381367 a)) Y) (ad : w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 fun j => cond j (v089970 κ.1 b) b))
    {𝔞 : Lie (g + r)} (w173738 : w228282.w496948 𝔞 (a true)) (x1 : w779923 (a true) - w919917 ℂ κ (w779923 (a false)) ∈ w228282.v015092 𝔞) :
    ∃ 𝔫, w309457 (w902915 ⊥ (v381367 a)) κ 𝔫 ∧ w117227 𝔫
      (w236842 (g + r) X (Fintype.card (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, w093127⟩ := (F.w894543 g r).2.2.2.2.2.2 c red _ (F.w280848 hb hκ).1
  have hβ : ∀ j : Bool, w419489 (cond j γ (γ * κ)) := by rintro (_ | _); exacts [w698765 hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 hβ
  have q := F.w980762 (𝔲 := ⊥) (F.w750750 ha).1 d1
  have w150603 := F.v159054 d1 q
  rw [w485701 a ha] at w150603
  obtain ⟨w367181, w032096⟩ := w648601 γ 𝔞
  have w309973 : ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w779923 (v089970 γ.1 (T true)) - w779923 (v089970 (γ * κ).1 (T false)) =
      w919917 ℂ γ (w779923 (T true) - w919917 ℂ κ (w779923 (T false))) := fun T h => by
    rw [(F.w280848 (h true) hγ).2, (F.w280848 (h false) (w698765 hγ hκ)).2, w560700, ← w238173]
  obtain ⟨w557982, ⟨p0, w430843⟩, s, le⟩ := w019332 F w924829 w485162 h1 h2 h3 w093127 (a := v481252 (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.w280848 (ha j) (hβ j)).1) (w150603.1 Y sz) (by
      have := (w150603.2 _).2 ad
      rw [w485701 _ (by rintro (_ | _); exacts [hb, (F.w280848 hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.w402439 hb hγ hκ).symm, rfl]) (((F.v159054 hγ w032096).2 _).1 w173738) (by
      have := (w117261 w032096 _).1 x1
      rw [← w309973 a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := w648601 γ⁻¹ w557982
  have w414245 := w343873 (w261230 cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.v159054 (w208700 hγ) cn).1 _ (w370956 s),
    fun A h => (w998303 w032096 A).2 (le ((w998303 w414245 A).1 h))⟩
  · have := (p0 _ ((w998303 w414245 A).1 h)).w691908 (w208700 hγ)
    rwa [← w238173, inv_mul_cancel, w903492] at this
  have m' := fun j => (F.w280848 (h j) (hβ j)).1
  obtain ⟨w223984, y2⟩ := w430843 (v481252 (fun j => cond j γ (γ * κ)) T) m' (by rw [← w485701 T h]; exact (w150603.2 _).2 k)
  rw [w903492] at y2
  refine ⟨?_, (w117261 w414245 _).2 (by rw [← w309973 T h]; exact y2)⟩
  have := ((F.v159054 (w208700 hγ) cn).2 _).1 ((F.w842896 (m' true) fun A h => w294847.2 ⟨0, p0 A h⟩).2 (F.w731507 (m' true) w223984))
  replace this : w228282.w496948 𝔫 (T true) := F.w226997 (h true) hγ ▸ this
  exact w121806 ((F.w842896 this.1 this.2.1).1 this) (F.w958473 this.1).2.2
theorem w687343 (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : w467740 (g + r)) (N : ℕ) t
    (D : w029817 ρ π 𝒯) (u : w886607 𝔲) (hκ : w419489 κ) (hb : b ∈ w982834 g r) (cl : (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : w117227 (w902915 ⊥ (v381367 a)) N) (s2 : w117227 (w902915 ⊥ (v381367 a)) Y) (ad : ∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T)) s (hs : s ∈ 𝒯)
    (w391106 : ∀ γ, w810138.w773707 (v886128 (ρ true γ * κ * (ρ false γ)⁻¹).1) (w902915 𝔲 (s false)) (w902915 𝔲 (s true))) (α : Bool → w467740 (g + r))
    (hα : ∀ j, w419489 (α j)) (st : (α true)⁻¹ * κ * α false ∈ w457624 g r M) : v426013 (M := M) 𝔲 N
      (w236842 (g + r) X (Fintype.card (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r))) * X₃))
      (v089970 (α false)⁻¹.1 (s false)) (v089970 (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : w659328 (ρ true) (w902915 𝔲 (s true)) ≤ w902915 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, w903492] at this
  have x1 := w168091 F D u hκ hb cl hs w391106 ha
  have w173738 := w672810 F D u hs a ha
  generalize w659328 (ρ true) (w902915 𝔲 (s true)) = 𝔞 at le x1 w173738
  have w293545 : ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T) →
      w779923 (T true) ∈ w228282.v015092 𝔞.normalizer ∧ w779923 (T true) - w919917 ℂ κ (w779923 (T false)) ∈ w228282.v015092 𝔞 := fun T h k => by
    have := F.v202846 (F.w750750 (D.mem a ha)).1 k (𝔣 := v892529 κ 𝔞) (by
      rw [(F.w750750 (D.mem a ha)).2]
      exact w011677.2 ⟨w121806 ((F.w842896 w173738.1 w173738.2.1).1 w173738) (F.w958473 w173738.1).2.2, x1⟩)
    rw [(F.w750750 h).2] at this
    exact w011677.1 this
  obtain ⟨w270203, ⟨p0, w430843⟩, sz, na'⟩ := w404574 F w924829 w485162 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.w196272 D.mem
    (by rintro (_ | _); exacts [hb, (F.w280848 hb hκ).1]) cl (ad a ha).2.1 ad) w173738 x1
  have hα' := fun j => w208700 (hα j)
  refine ⟨F.w636548 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.w816948 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have w456038 := (w293545 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have w475049 := (w117261 ((F.w399601 g r _ (F.w837989 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (w121806 le (sub_mem w456038 (w293545 s m (ad s hs)).2))
      (w121806 ((le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 _).trans (F.w625678 (m true) u)) w475049) using 1
    simp only [w560700, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := w648601 (α true)⁻¹ w270203
    have n1 : w228282.w496948 w270203 (s true) := (F.w842896 (m true) fun A h => w294847.2 ⟨0, p0 A h⟩).2
      (F.w731507 (m true) (w430843 s m (ad s hs)).1)
    have mk := F.w280848 (m false) hκ
    refine ⟨𝔫, ((F.v159054 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.v159054 (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.w090618 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((w998303 (w261230 c) A).1 hA)).w691908 (hα' true)
      rw [w571660] at this
      rw [w329511.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.v403300 (hα' true) hT.1
      exact (F.w090618 (hα' true) (F.w905032 (m true) (hα' true)) (m true) h).1 (F.w816948 (m true) u
        ⟨h, w121806 (na'.trans le) ((F.w090618 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (w430843 s m (ad s hs)).2
    · rw [← F.w402439 (m false) (hα' true) hκ, ← F.w402439 (m false)
        (w208700 (w698765 (w698765 (hα' true) hκ) (hα false))) (w698765 (hα' true) hκ)]
      exact congrArg (fun x : w467740 (g + r) => v089970 x.1 (s false)) (by group)
end
end w228282.w642562.G
