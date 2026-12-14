import P.M95580
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w362404 {R : Type} [CommRing R] {G : ℕ} (γ δ : w467740 G) : w919917 R γ (w154094 R δ - 1) = w154094 R (γ * δ * γ⁻¹) - 1 := by
  rw [w919917, mul_sub, sub_mul, mul_one, w886952, w192163, w192163]
theorem w755921 {R : Type} [CommRing R] {G : ℕ} {δ : w467740 G} (h : (w154094 R δ - 1) * (w154094 R δ - 1) = 0) (y : v460876 G R) :
    2 • ((w154094 R δ - 1) * y - y * (w154094 R δ - 1)) = w919917 R δ y - w919917 R δ⁻¹ y ∧ 2 • (w919917 R δ y - y) =
      2 • ((w154094 R δ - 1) * y - y * (w154094 R δ - 1)) + ((w154094 R δ - 1) * ((w154094 R δ - 1) * y - y * (w154094 R δ - 1)) -
        ((w154094 R δ - 1) * y - y * (w154094 R δ - 1)) * (w154094 R δ - 1)) := by
  have e : w154094 R δ⁻¹ = 1 - (w154094 R δ - 1) := by
    linear_combination (norm := noncomm_ring) w154094 R δ⁻¹ * h - w428556 (R := R) δ * (w154094 R δ - 1 - 1)
  rw [w919917, w919917, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem w446195 {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem w568881 {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : w467740 G) : w292559 K (w154094 ℚ δ - 1) = w154094 K δ - 1 := by
  rw [w230349, w911321, w476561]

theorem w318008 {G : Type} [Group G] {π : Bool → G →* w467740 g} {𝒯} (D : w889322 π 𝒯) (R : G)
    (h1 : ∀ γ, (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) * (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, w238469 (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, w810138.w496948 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => w154094 ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, w919917 ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨w919917 ℚ (π true γ), w998033 _⟩, w080670 _⟩ : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((w362404 _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := w249103 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (w755921 (h1 δ) b).1] at this
      exact w446195 (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact w770359
    | add x y _ _ a b => exact w852698 a b
    | smul c x _ a => exact w826335 c a
  · obtain ⟨Z, w617143, w020316⟩ := D.split true
    have w456038 := w020316 (w398963 𝒰) (fun γ => w749201 (st γ)) τ hτ _ (w646576 hA)
    have w475049 : Z * w292559 ℝ A - w292559 ℝ A * Z = 0 := w476797 (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := w617143 (γ * R * γ⁻¹)
      have e' := w428556 (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * w292559 ℝ _ - w292559 ℝ _ * Z = 0
      rw [w568881]
      unfold w919917 at e
      generalize w154094 ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize w154094 ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert w456038 using 1
    change _ * w292559 ℝ A - w292559 ℝ A * _ = _ * w292559 ℝ A - w292559 ℝ A * _
    linear_combination (norm := noncomm_ring) w475049

theorem w130066 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) {a s : w300491 g} {𝒰 𝔥 : Lie g} {S : Set (v460876 g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (w173738 : w810138.w496948 𝒰 a) (w131407 : w810138.w496948 𝒰 s)
    (w537118 : ∀ x ∈ S, x ∈ (w810138.v804134 a).normalizer) (w833695 : ∀ x ∈ S, x ∈ (w810138.v804134 s).normalizer) (w541482 : w040329 s ∈ w398963 (w810138.v804134 a))
    (ha : w810138.w668408 𝔥 a) (hn : 𝔥 ≤ (w810138.v804134 a).normalizer) : ∃ (ε : v460876 g ℚ) (𝔨 : Lie g), w988864 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : v460876 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (w250711 ε) ∧ w522554 𝔨 ∧ w292559 ℝ ε * w040329 s ∈ w398963 𝔨 ∧ w810138.v460018 𝔨 s ⊆ w810138.v460018 (w810138.v804134 s) s := by
  obtain ⟨ε, E⟩ := v874003 l1 w173738
  have w542968 : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have w697152 : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (w285968 g).2.2.2.2 a w173738.1
  have as := ((w285968 g).2.2.2.2 s w131407.1).1
  have u1 : 𝒰 ≤ w810138.v804134 a := w697152 _ fun x hx => w616773 l1 w285968 w924829 am (w173738.2.1 x (w542968 x hx)) (sq x hx) (w537118 x hx)
  have w780697 := w001658 (U := w810138.v804134 a) fun A hA => w960584.1 (lm _ (((w285968 g).2.2.1 𝒰 _).2 w173738.2.2) hA)
  have w991243 := w001658 (U := 𝔥) fun A hA => w960584.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : w810138.w668408 𝔥 s := ⟨w131407.1, ha.2.1, w627527 u4 w541482⟩
  have w694113 : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, w617143, w020316, -⟩ := w883369 l1 w924829 (w405687 am) (w991243 (w292559 ℝ A) (w646576 hA))
    convert w780697 _ w617143 y hy using 1
    linear_combination (norm := noncomm_ring) (w020316 y (w627527 u1 hy)).1
  have w879939 : ∀ X ∈ w398963 𝔥, w292559 ℝ ε * X - X * w292559 ℝ ε = 0 := w480038 (U := ⊥) fun A hA => by
    change w292559 ℝ ε * w292559 ℝ A - w292559 ℝ A * w292559 ℝ ε = 0
    rw [← w838420, ← w838420, w694113 A hA, sub_self]
  let 𝔨 : Lie g := w249103 (· ∈ 𝔥.toSubmodule.map (w250711 ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, w922871 hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * w694113 B hB * A - ε * w694113 A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ w398963 𝔥, w292559 ℝ ε * X ∈ w398963 𝔨 := w134771 (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change w292559 ℝ ε * w292559 ℝ A ∈ _
    rw [← w838420]; exact w646576 (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : w522554 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold w238469 at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * w694113 A hA
  have w175595 := w879939 _ hs.2.2
  have sq' := ((l1 g).1 s w131407.1).1
  have w183657 : w810138.w496948 𝔨 s := ⟨w131407.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((w405687 hs).2.2 A hA) using 1
    change _ * w292559 ℝ (ε * A) - w292559 ℝ (ε * A) * _ = _ * (_ * w292559 ℝ A - w292559 ℝ A * _)
    rw [w838420]
    linear_combination (norm := noncomm_ring) -(w175595 * w292559 ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), w337954 (K := ℝ) ((w838420 ε x).trans (E.unit _ (w646576 hx)))⟩,
    w694113, fun φ h => E.comm φ (w480038 fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((w497427 g 𝔨 s w183657).2.2.2.1 _ (w405687 as)).1.2 fun Y ⟨w223984, y2⟩ => ?_⟩
  · change w292559 ℝ φ * w292559 ℝ A - w292559 ℝ A * w292559 ℝ φ ∈ _
    rw [← w838420, ← w838420, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change w040329 s * Y + Y * w040329 s = 0 at y2
    refine w363900 sq' as.2.2 y2 (w001658 (fun A hA => w960584.1 (w697152 _ w833695 hA)) Y (w446195 ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (w398963 𝔥).map (LinearMap.mulLeft ℝ (w292559 ℝ ε)) := w134771 LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, w646576 hA, (w838420 ε A).symm⟩) Y w223984
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have w838305 := add_mem x1 ((w924829 g 𝔥 s (w405687 hs)).1 X x1)
    have w862646 : w040329 s * (X + w040329 s * X * w040329 s) + (X + w040329 s * X * w040329 s) * w040329 s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * w040329 s + w040329 s * X * sq'
    obtain ⟨z, w617143, w020316, w209388⟩ := w883369 l1 w924829 w131407 (w780697 _ (w363900 sq' w541482 w862646 (w991243 _ w838305 _ w541482)))
    have w574720 := E.kill _ z fun x hx => w476797 (LinearMap.mulRight ℝ z) ⊥ (fun x hx => w199536 l1 w285968 w924829 w131407 (w209388 w862646)
      (fun y hy => (w020316 y hy).1) (w646576 (w542968 x hx)) (by rw [← w838420, sq x hx, w884746])) x (hS.le hx)
    convert w617143 using 1
    linear_combination (norm := noncomm_ring) E.unit _ w617143 + w574720 - w175595 * X * w040329 s - y2 * w040329 s + w292559 ℝ ε * X * sq'

end w228282.w642562.G
