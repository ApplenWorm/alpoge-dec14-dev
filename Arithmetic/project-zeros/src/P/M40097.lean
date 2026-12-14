module

public import P.M15920
public import P.M02706
public import P.M23028
public import P.M69489
public import P.M11702
public import P.M42036
public import P.M37888
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w235064 (E : w541013 L) (x y : E.w.W.M.F) : w530770 x y ≤ w530770 (E.S.v040221 x) (E.S.v040221 y) := by
  have h1 := w379801.w704844.w659298 E.S x
  have h2 := w379801.w704844.w659298 E.S y
  have h3 := w379801.w704844.w167573 E.S x y
  have h4 : 0 ≤ dist (E.S.v040221 x) (E.S.v040221 y) := dist_nonneg
  have h5 : dist (E.S.v040221 x) (E.S.v040221 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2 ≤
    (w225675 (E.S.v040221 x) ^ 2 + w225675 (E.S.v040221 y) ^ 2 - dist (E.S.v040221 x) (E.S.v040221 y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem w748411 {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem w678584 {Z u eT : ℝ} (κ k : ℕ) (w512847 : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have w081952 : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ w081952
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have w577635 : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← w577635, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have w336062 : Z * u ≤ w := by
    rw [← w577635]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w081952 (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have w391890 : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have w368782 : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [w368782]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem w376039 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → w192698 E m r₁ r₂ F F' → w262670 E m r₁ r₂ t q → E.w295295 X →
      E.w039934 F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.w039934 F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w954382.w954854 (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := w541013.w696611 (L := L) κ
  obtain ⟨c₃, h₃⟩ := w541013.w776504 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  have w463963 : E.v364617 c₂ := hE.mono (by omega)
  have w530396 : E.v364617 c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, w677183, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, w369767 (X z) := w928864.w613329 hX
  have w035651 : ∀ z, E.w323743 m (E.v500975 (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, w677183, w481474.w680212 E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have w450832 : ∀ z, E.w323743 m (E.v500975 (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, w677183, w481474.w680212 E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have w050328 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.w654594, E.w989337, h4⟩
  have w252960 : ∀ {a : w354910 L} (z : Option ι), E.w323743 m a (q z) → w521195 (E.ℛ.w293067 a (q z) (X z)) := by
    intro a z h
    have ht' := w050328 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.w252960 (X z) ht' h5 (hU z)
  have fix : ∀ {a : w354910 L} (z : Option ι), E.w323743 m a (q z) → v050344 (X z) (E.ℛ.w293067 a (q z) (X z)) := by
    intro a z h
    have ht' := w050328 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.w158919 (fun z => E.v500975 (F (t z).1)) q X =
      E.ℛ.w293067 (E.v500975 (F (t none).1)) (q none) (X none) ⊞₂
        E.w158919 (fun i => E.v500975 (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    w928864.w352778 hX (fun z => E.ℛ.w293067 (E.v500975 (F (t z).1)) (q z) (X z)) (fun z => w252960 z (w035651 z))
      (fun z => fix z (w035651 z))
  have hsB : E.w158919 (fun z => E.v500975 (F' (t z).2)) q X =
      E.ℛ.w293067 (E.v500975 (F' (t none).2)) (q none) (X none) ⊞₂
        E.w158919 (fun i => E.v500975 (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    w928864.w352778 hX (fun z => E.ℛ.w293067 (E.v500975 (F' (t z).2)) (q z) (X z)) (fun z => w252960 z (w450832 z))
      (fun z => fix z (w450832 z))
  have w802905 := w928864.w582259 hX (fun z => E.ℛ.w293067 (E.v500975 (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.w293067 (E.v500975 (F (t z).1)) (q z) (X z)) (fun z => w252960 z (w035651 z)) (fun z => w252960 z (w035651 z))
    (fun z => fix z (w035651 z)) (fun z => fix z (w035651 z))
  have w538570 := w928864.w582259 hX (fun z => E.ℛ.w293067 (E.v500975 (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.w293067 (E.v500975 (F' (t z).2)) (q z) (X z)) (fun z => w252960 z (w035651 z)) (fun z => w252960 z (w450832 z))
    (fun z => fix z (w035651 z)) (fun z => fix z (w450832 z))
  have w179563 := w928864.w582259 hX (fun z => E.ℛ.w293067 (E.v500975 (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.w293067 (E.v500975 (F (t z).1)) (q z) (X z)) (fun z => w252960 z (w450832 z)) (fun z => w252960 z (w035651 z))
    (fun z => fix z (w450832 z)) (fun z => fix z (w035651 z))
  have w413218 := w928864.w582259 hX (fun z => E.ℛ.w293067 (E.v500975 (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.w293067 (E.v500975 (F' (t z).2)) (q z) (X z)) (fun z => w252960 z (w450832 z)) (fun z => w252960 z (w450832 z))
    (fun z => fix z (w450832 z)) (fun z => fix z (w450832 z))
  have w970366 := h₁ E w371426 m (fun z => E.v500975 (F (t z).1)) q X hcard w035651 hX
  have w536415 := h₁ E w371426 m (fun z => E.v500975 (F' (t z).2)) q X hcard w450832 hX
  have n746359 := h₃ E w530396 m (q none) (E.v500975 (F (t none).1)) (X none) (w035651 none) (hU none)
  have w549509 := h₂ E w463963 m (fun z => E.v500975 (F (t z).1)) q X hcard w035651 hU
  have w308373 := h₂ E w463963 m (fun z => E.v500975 (F' (t z).2)) q X hcard w450832 hU
  have hab := v476373.w389633 E.ℛ (by omega : 1 ≤ E.w229224) (w050328 (w035651 none)) (w050328 (w450832 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at w549509
  rw [hsB] at w308373
  unfold w541013.w039934
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.w293067 (E.v500975 (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.w293067 (E.v500975 (F' (t none).2)) (q none) (X none) with hb
  set Y := E.w158919 (fun i => E.v500975 (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.w158919 (fun i => E.v500975 (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have w852695 : w530770 a Y = 0 := w802905
  have w796814 : w530770 a V = 0 := w538570
  have w714067 : w530770 b Y = 0 := w179563
  have w000427 : w530770 b V = 0 := w413218
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have w512847 : 100 ≤ E.Z := E.w472339
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have w179122 : w530770 (E.S.v040221 a) (E.S.v040221 Y) ≤ u ^ 2 := hu2 ▸ w970366
  have w557081 : w530770 (E.S.v040221 b) (E.S.v040221 V) ≤ u ^ 2 := hu2 ▸ w536415
  have dA : dist (E.S.v040221 (a ⊞₂ Y)) (E.S.v040221 a ⊞₂ E.S.v040221 Y) ≤ 2 * u := by
    apply w748411 (by positivity)
    have := w379801.w704844.w224839 E.S a Y
    rw [w852695] at this
    nlinarith
  have w187344 : dist (E.S.v040221 (b ⊞₂ V)) (E.S.v040221 b ⊞₂ E.S.v040221 V) ≤ 2 * u := by
    apply w748411 (by positivity)
    have := w379801.w704844.w224839 E.S b V
    rw [w000427] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 a b := hab
  have w022538 : w225675 a ^ 2 ≤ E.Z ^ 2 := n746359
  have w996028 : w225675 (E.S.v040221 a) ≤ E.Z := by
    rw [w379801.w704844.w659298 E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 w022538
  have w908969 : w225675 (E.S.v040221 (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [w379801.w704844.w659298 E.S]; exact w549509
  have w851644 : w225675 (E.S.v040221 (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [w379801.w704844.w659298 E.S]; exact w308373
  set w365380 := E.S.v040221 a with w207605
  set w744003 := E.S.v040221 b with w877478
  set w962793 := E.S.v040221 Y with w488809
  set w919233 := E.S.v040221 V with w433663
  set w379299 := E.S.v040221 (a ⊞₂ Y) with hRA
  set w506671 := E.S.v040221 (b ⊞₂ V) with w544230
  have w116199 : w225675 (w365380 ⊞₂ w962793) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (w365380 ⊞₂ w962793) 0 ≤ dist (w365380 ⊞₂ w962793) w379299 + dist w379299 0 := dist_triangle _ _ _
    have h2 : dist (w365380 ⊞₂ w962793) w379299 ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist w379299 0 ≤ E.Z ^ (κ + 1) := w908969
    show dist (w365380 ⊞₂ w962793) 0 ≤ _
    linarith
  have w674330 : w530770 w365380 (w744003 ⊞₂ w919233) + w530770 w962793 (w744003 ⊞₂ w919233) ≤ w530770 (w365380 ⊞₂ w962793) (w744003 ⊞₂ w919233) := by
    have := w903466.w828581 (w744003 ⊞₂ w919233) w365380 w962793
    rwa [w903466.w044525 (w744003 ⊞₂ w919233) w365380, w903466.w044525 (w744003 ⊞₂ w919233) w962793, w903466.w044525 (w744003 ⊞₂ w919233)] at this
  have w399631 := w903466.w828581 w962793 w744003 w919233
  have w514551 : 0 ≤ w530770 w962793 w744003 := by
    have := w235064 E Y b
    rwa [w903466.w044525 Y b, w714067] at this
  have w532452 := w903466.w000746 w365380 w506671 (w744003 ⊞₂ w919233)
  have w760360 : w530770 a b ≤ w530770 w365380 w506671 := by
    have h1 := w235064 E a (b ⊞₂ V)
    have h2 := w903466.w828581 a b V
    rw [w796814] at h2
    linarith
  have w852352 := w903466.w000746 w506671 (w365380 ⊞₂ w962793) w379299
  rw [w903466.w044525 w506671 (w365380 ⊞₂ w962793), w903466.w044525 w506671 w379299] at w852352
  have w771264 := w903466.w000746 (w365380 ⊞₂ w962793) (w744003 ⊞₂ w919233) w506671
  have e1 : w225675 w365380 * dist w506671 (w744003 ⊞₂ w919233) ≤ E.Z * (2 * u) :=
    mul_le_mul w996028 w187344 dist_nonneg (by linarith)
  have e2 : w225675 w506671 * dist (w365380 ⊞₂ w962793) w379299 ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul w851644 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have w694113 : w225675 (w365380 ⊞₂ w962793) * dist (w744003 ⊞₂ w919233) w506671 ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul w116199 (by rw [dist_comm]; exact w187344) dist_nonneg (by positivity)
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.w654594
    have w857782 : 1 ≤ E.sc.T := by linarith [E.sc.w487912]
    have w404670 : 0 < E.sc.T := by linarith
    have w650637 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have w462571 : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.w229224 := by
      rw [← pow_add]; exact pow_le_pow_right₀ w857782 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) w462571) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) w650637 _)
  have hB := w678584 κ k w512847 hu w251178
  linarith

end w920300.w541013.w983074

end
