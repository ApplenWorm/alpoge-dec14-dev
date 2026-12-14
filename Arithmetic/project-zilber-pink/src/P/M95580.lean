import P.M53067
import P.M18827
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def w250711 (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def w566685 (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem w305865 {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ w821985 K U, ∀ z ∈ w821985 K V, Y * z ∈ w821985 K W := fun Y hY z hz =>
  w983115 (w566685 z) _ (fun A hA => w983115 (w250711 (w292559 K A)) _ (fun b hb => by
    have := w756336 (K := K) (h A hA b hb)
    rwa [w838420] at this) z hz) Y hY
theorem w062407 (A : Matrix n n ℚ) : (w292559 K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem w476797 {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (w292559 K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (w292559 K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [w884746, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [w683034, map_add]; exact add_mem a b
  | smul c x _ a => rw [w416185, map_smul]; exact V.smul_mem _ a
theorem w188103 [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem w001658 {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ w398963 U, ∀ Z ∈ w398963 V, Y * Z - Z * Y ∈ w398963 W :=
  w593714 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : v804937) {τ : w300491 g} {κ : Type} [Fintype κ]
include l1
theorem v253188 (hτ : τ ∈ w499241 g) {W : Submodule ℚ (Matrix (w613553 g) κ ℚ)} (hW : ∀ w ∈ W, w040329 τ * w292559 ℝ w ∈ w821985 ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((w292559 ℝ x)ᵀ * J (Fin g) ℝ * (w040329 τ * w292559 ℝ x)).trace = 0 :=
    w983115 (traceLinearMap κ ℝ ℝ ∘ₗ w250711 ((w292559 ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := w062407 (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, w838420, w838420, w796599, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine w337954 (K := ℝ) ((w188103 ((l1 g).1 τ hτ).2.2.1 ?_).trans w884746.symm)
  rw [w814766, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem v989340 {𝒰 : Lie g} (hn : w810138.w496948 𝒰 τ) {B : Submodule ℚ (Matrix (w613553 g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, w040329 τ * w292559 ℝ w ∈ w821985 ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := w305865 (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, w040329 τ * w292559 ℝ w ∈ w821985 ℝ W := w476797 (w250711 (w040329 τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (w756336 hw)) (m _ (w756336 hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change w040329 τ * (w292559 ℝ x * w292559 ℝ w) - w292559 ℝ x * (w040329 τ * w292559 ℝ w) + w292559 ℝ x * (w040329 τ * w292559 ℝ w) ∈ w821985 ℝ W at this
    rw [sub_add_cancel] at this
    rw [w838420]; exact this)
  let w439279 : LinearMap.BilinForm ℚ (Matrix (w613553 g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have w785338 : w439279.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) w785338).2 (Submodule.disjoint_def.2 fun x hx ho =>
    v253188 l1 hn.1 hW hx fun w hw => w785338 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, w456038, b₂, w475049, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, w456038, fun x hx => v253188 l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le w456038))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    w785338 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 w475049 _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure w988864 (𝒰 : Lie g) (ε : v460876 g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ w398963 𝒰, w292559 ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (w613553 g) κ ℝ), (∀ x ∈ 𝒰, w292559 ℝ x * b = 0) → w292559 ℝ ε * b = 0
  comm : ∀ A : v460876 g ℚ, (∀ y ∈ w398963 𝒰, w292559 ℝ A * y - y * w292559 ℝ A ∈ w398963 𝒰) → A * ε = ε * A
theorem v874003 (l1 : v804937) {τ : w300491 g} {𝒰 : Lie g} (hn : w810138.w496948 𝒰 τ) : ∃ ε, w988864 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := v989340 l1 hn (κ := w613553 g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => w713244.2 fun _ => trivial) 1 trivial
  have w049053 : ∀ (κ : Type) (Y : Matrix κ (w613553 g) ℝ), (∀ x ∈ 𝒰, Y * w292559 ℝ x = 0) → Y * w292559 ℝ ε = 0 := fun κ Y h =>
    w476797 (w250711 Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * w292559 ℝ (x * w) = 0
      rw [w838420, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have w513829 := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold w238469 at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := w337954 (K := ℝ) (by
    rw [w838420, w884746]; exact w049053 _ _ fun x hx => by rw [← w838420, a1 x hx, w884746])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ w398963 𝒰, (1 - w292559 ℝ ε) * y = 0 := w134771 (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * w292559 ℝ x = 0
    rw [← w911321, ← w230349, ← w838420, ← w884746]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + w513829 * (1 - ε) * x
  have w780697 : ∀ y ∈ w398963 𝒰, y * (1 - w292559 ℝ ε) = 0 := w134771 (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change w292559 ℝ x * _ = 0
    rw [← w911321, ← w230349, ← w838420, e2 x hx, w884746]
  have w429742 : ∀ (κ : Type) (b : Matrix (w613553 g) κ ℝ), (∀ x ∈ 𝒰, w292559 ℝ x * b = 0) → w292559 ℝ ε * b = 0 := fun κ b h => by
    have := w049053 κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (w658008 (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← w796599, ← w838420, ← adj, w838420, w796599, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, w429742, fun A h => w337954 (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + w513829 * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have w747348 := w049053 _ ((1 - w292559 ℝ ε) * w292559 ℝ A) fun x hx => by
      have m : w292559 ℝ x ∈ w398963 𝒰 := w646576 hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * w292559 ℝ A
    have w583709 := w429742 _ (w292559 ℝ A * (1 - w292559 ℝ ε)) fun x hx => by
      have m : w292559 ℝ x ∈ w398963 𝒰 := w646576 hx
      linear_combination (norm := noncomm_ring) w292559 ℝ A * w780697 _ m - w780697 _ (h _ m)
    rw [w838420, w838420]
    linear_combination (norm := noncomm_ring) w747348 - w583709

theorem w246079 (l1 : v804937) {τ : w300491 g} (hτ : τ ∈ w499241 g) {z : v460876 g ℝ} (h : z * w040329 τ = w040329 τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := w379283 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have w513829 := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(w040329 τ * J (Fin g) ℝ)) (by
    unfold w814766; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - w513829), transpose_transpose,
    show zᵀ * w814766 τ * z * -(w040329 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold w814766
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * w040329 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem w168913 (x : v460876 g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem w883369 (l1 : v804937) (w924829 : w311857) {𝔩 : Lie g} {τ : w300491 g} (hn : w810138.w496948 𝔩 τ) {X : v460876 g ℝ}
    (h : ∀ Y ∈ w398963 𝔩, X * Y - Y * X ∈ w398963 𝔩) : ∃ z, X - z ∈ w398963 𝔩 ∧ (∀ Y ∈ w398963 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (w040329 τ * X + X * w040329 τ = 0 → w040329 τ * z + z * w040329 τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, w560602, -, w142267⟩ := w924829 g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (w560602 N).1 a3
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w142267 N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize v987712 (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (w398963 𝔩).smul_mem (N : ℝ)⁻¹ (w747348 X)
  have w059037 := w001658 (U := 𝔩) fun _ a _ b => w922871 a b
  have o : ∀ Y ∈ w398963 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, w462446, w583709 Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z w512847 => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (w059037 _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (w059037 Y hY Z w512847)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : w040329 τ * ((2⁻¹ : ℝ) • (X * w040329 τ)) - (2⁻¹ : ℝ) • (X * w040329 τ) * w040329 τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show w040329 τ * (X * w040329 τ) - X * w040329 τ * w040329 τ = X + X by
        linear_combination (norm := noncomm_ring) k * w040329 τ - 2 * X * s]
      module
    have e2 := w810668 ((2⁻¹ : ℝ) • (X * w040329 τ))
    rw [e1] at e2
    have w694113 : w040329 τ * e X + e X * w040329 τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * w040329 τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, w694113]; simp
theorem w405687 {𝔪 : Lie g} {τ : w300491 g} (h : w810138.w668408 𝔪 τ) : w810138.w496948 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => w001658 (fun _ a _ b => w922871 a b) _ h.2.2 _ (w646576 hA)⟩
theorem w616773 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) {𝔪 : Lie g} {τ : w300491 g} (h : w810138.w668408 𝔪 τ) {x : v460876 g ℚ} (x1 : w238469 x)
    (w838305 : x * x = 0) (w862646 : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, w617143, w020316, -⟩ := w883369 l1 w924829 (w405687 h) (w001658 (fun _ a => w960584.1 a) (w292559 ℝ x) (w646576 w862646))
  have s := w253527 (w658008 (K := ℝ) x1) (w275349 w285968 h.2.1 w617143)
  rw [sub_sub_cancel] at s
  have w023185 : w292559 ℝ x * w292559 ℝ x = 0 := by rw [← w838420, w838305, w884746]
  obtain ⟨c1, c2⟩ := w020316 _ w617143
  have t : (z * w292559 ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * w023185 - z * c1 * w292559 ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (w246079 l1 h.1 (w020316 _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, w168913, c2, neg_zero])
  rw [this, sub_zero] at w617143
  exact w230034 (U := 𝔪.toSubmodule) w617143
theorem w225675 (w285968 : w129794) {τ : w300491 g} (hτ : τ ∈ w499241 g) {A : v460876 g ℚ} (h : w292559 ℝ A * w040329 τ - w040329 τ * w292559 ℝ A ∈ w398963 (w810138.v804134 τ)) :
    A ∈ (w810138.v804134 τ).normalizer := w960584.2 fun _ hb =>
  (((w285968 g).2.2.2.2 τ hτ).2 (v512875 A (w810138.v804134 τ)) (w110118 ((w285968 g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem w363900 {𝔪 : Lie g} {j Y : v460876 g ℝ} (s : j * j = -1) (hj : j ∈ w398963 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ w398963 𝔪) : Y ∈ w398963 𝔪 := by
  refine ((w398963 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert w001658 (fun _ a _ b => w922871 a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem w399479 {A : v460876 g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem w199536 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) {𝒰 : Lie g} {τ : w300491 g} (hn : w810138.w496948 𝒰 τ) {Y x : v460876 g ℝ}
    (a : w040329 τ * Y + Y * w040329 τ = 0) (c : ∀ y ∈ w398963 𝒰, Y * y = y * Y) (hx : x ∈ w398963 𝒰) (w838305 : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (w924829 g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have w915672 := c _ (w480038 hn.2.2 x hx)
  have w076561 := w275349 w285968 hn.2.1 (sub_mem hx m)
  unfold w238469 at w076561
  have p0 : (x + w040329 τ * x * w040329 τ) * Y = 0 := w399479 (by
    generalize w040329 τ = j at *
    linear_combination (norm := noncomm_ring) j * w915672 - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have w766485 : (x - w040329 τ * x * w040329 τ) * w040329 τ = w040329 τ * (x - w040329 τ * x * w040329 τ) := by
    linear_combination (norm := noncomm_ring) s * x * w040329 τ - w040329 τ * x * s
  have w219224 : (x - w040329 τ * x * w040329 τ) * (x - w040329 τ * x * w040329 τ) * Y = 0 := by
    generalize w040329 τ * x * w040329 τ = u at *
    linear_combination (norm := noncomm_ring) 4 * w838305 * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have w450000 : (x - w040329 τ * x * w040329 τ) * Y = 0 := w188103 a3 (by
    generalize x - w040329 τ * x * w040329 τ = k at *
    rw [← trace_zero (w613553 g) ℝ, transpose_mul, w814766]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * w766485 * k * Y + Yᵀ * J (Fin g) ℝ * w040329 τ * w219224
      - Yᵀ * w076561 * w040329 τ * k * Y)
  exact w399479 (by linear_combination (norm := noncomm_ring) p0 + w450000)

end w228282.w642562.G
