import P.M01083
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex Filter Topology w810138 w810138.w994896 w810138.w527224 w810138.w954241
variable {g r : ℕ}

def w954871 (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (w613553 g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem w735971 (z : Fin g → ℂ) : w954871 g z ∘ .inl = z := rfl
theorem w669334 (z : Fin g → ℂ) : w954871 g z ∘ .inr = 0 := rfl
def w385834 (τ : w300491 g) (x : w613553 g → ℂ) (z : Fin g → ℂ) : ℂ := w864701 τ (x + w954871 g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem w734081 (τ : w300491 g) (x : w613553 g → ℂ) (z : Fin g → ℂ) : w385834 τ x z = ∑' n, ex ((w684624 n - x ∘ .inr) ⬝ᵥ τ *ᵥ (w684624 n - x ∘ .inr) / 2 +
    (w684624 n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [w385834, w864701, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + w954871 g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + w954871 g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← w958366, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem w368974 (τ : w300491 g) (x : w613553 g → ℂ) : w385834 τ x 0 = w864701 τ x := by simp [w385834, w287139]
theorem w932225 (τ : w300491 g) (x : w613553 g → ℂ) (z : Fin g → ℂ) : w385834 τ (-x) (-z) = w385834 τ x z := by
  rw [w385834, w385834, map_neg, ← neg_add, w453581, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem w092796 (τ : w300491 g) (x : w613553 g → ℂ) (z : Fin g → ℂ) (n : v574918 g) :
    w385834 τ (x + w684624 n) z = ex (v458770 n / 2 + v407895 (J (Fin g) ℤ) (w684624 n) x / 2) * w385834 τ x z := by
  rw [w385834, w385834, add_right_comm, w177974, show w994896.w344779 n = ex (v458770 n / 2) by rw [w994896.w344779, w951634]; rfl, mul_right_comm,
    mul_comm (w864701 _ _), ← mul_assoc, w830697, w825177 _ (w954871 g z), w735971, w669334, show (x + w684624 n) ∘ Sum.inr = x ∘ .inr + w684624 n ∘ .inr from rfl]
  simp only [← w958366, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem w687689 {τ : w300491 g} (h : τ ∈ w499241 g) {a b c d y : w613553 g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (w385834 τ a p * w385834 τ b q * w385834 τ c s * w385834 τ d t) =
      ∑ m : w613553 g → Fin 2, ex (v407895 (J (Fin g) ℤ) y (w684624 (v229546 m)) / 2) *
        (w385834 τ (a + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (p + w) * w385834 τ (b + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (q + w) *
          w385834 τ (c + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (s + w) * w385834 τ (d + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (t + w)) := by
  have R := w404077 h (a := a + w954871 g p) (b := b + w954871 g q) (c := c + w954871 g s) (d := d + w954871 g t) (y := y + w954871 g w) (by
    have := congrArg (w954871 g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [w385834]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize w684624 (v229546 m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + w954871 g (z + w) = x + w954871 g z + (y + w954871 g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have w838305 : ∀ x : w613553 g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := w763089 e2 e'
  have w773159 := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (w864701 _ _), mul_mul_mul_comm (_ * w864701 _ _), mul_mul_mul_comm (_ * w864701 _ _), mul_right_comm,
    ← mul_assoc (ex (v407895 _ y _ / 2)), mul_right_comm (ex (v407895 _ y _ / 2))]
  simp only [← w958366, w838305, w537553, w825177 (w954871 g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), w735971, w669334,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at w773159 ⊢
  congr 2
  linear_combination r1 / 2 + w773159 / 4
theorem w667873 {τ : w300491 g} (hτ : τ ∈ w499241 g) (x : w613553 g → ℂ) (z : Fin g → ℂ) : ∃ m, w385834 τ (x + (2 : ℂ)⁻¹ • w684624 m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, w864701 τ (x + w954871 g z + (2 : ℂ)⁻¹ • w684624 m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (w714227 _)
  generalize x + w954871 g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (w235055 hτ)
  replace hp : w864701 τ p ≠ 0 := hp
  have w464246 := fun p => ((w689125 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (w464246 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (w464246 p) (fun t _ => by
    have := w404077 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, w453581, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem w735516 {τ : w300491 g} (h : τ ∈ w499241 g) (x : w613553 g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => w385834 τ x (z + s • v) := by
  simp only [w385834, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((w689125 h).2 _ _).mul (by fun_prop)

theorem w571579 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← w228187, Int.cast_natCast]
theorem v485831 {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (w571579 _ _).trans (w001669 s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def w175595 {M : ℕ} (c : w529675 g M) : v574918 g := fun i => ((c i : ℕ) : ℤ)
def w204303 (M : ℕ) (τ : w300491 g) (a : v574918 g) : (Fin g → ℂ) → ℂ := w385834 τ ((M : ℂ)⁻¹ • w684624 a)
theorem w986420 (M : ℕ) (τ : w300491 g) (a : v574918 g) (z : Fin g → ℂ) : w204303 M τ (-a) (-z) = w204303 M τ a z := by
  rw [w204303, w204303, map_neg, smul_neg, w932225]
theorem w769913 {M : ℕ} (τ : w300491 g) (c : w529675 g M) : w204303 M τ (w175595 c) 0 = w814753 M τ c :=
  (w368974 _ _).trans ((w447723 τ (w175595 c) M).symm.trans (by simp [w814753, w175595]))
theorem v040221 {M : ℕ} (h : 0 < M) (a : v574918 g) : ∃ (c : w529675 g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - w175595 c i) ∧
    ∀ τ z, w204303 M τ a z = ex (k / (2 * M)) * w204303 M τ (w175595 c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : w529675 g M) (n : v574918 g), a = w175595 c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * v458770 n + v657442 n (w175595 c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [w204303, w204303, map_add, w959317, smul_add, Int.cast_natCast, inv_smul_smul₀ this, w092796, w163786, w060525]
  congr 2; push_cast; field_simp
theorem w755921 {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • w684624 (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • w684624 a + (2 : ℂ)⁻¹ • w684624 m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, w959317, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem v500975 {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : w300491 g} (hτ : τ ∈ w499241 g) (a : v574918 g) :
    ∃ p : w529675 g M, w814753 M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + w175595 p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := w667873 hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • w684624 a) 0
  rw [← w755921 (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := v040221 h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, w769913 τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + w175595 p i, by linear_combination ht⟩
theorem w489787 {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : v574918 g} (e : a + b + c + d = s + s) :
    ∃ (n : (w613553 g → Fin 2) → ℕ) (p : (w613553 g → Fin 2) → Fin 4 → w529675 g M), ∀ τ ∈ w499241 g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (w204303 M τ a x * w204303 M τ b y * w204303 M τ c z * w204303 M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (w204303 M τ (w175595 (p η 0)) (-(z + w)) * w204303 M τ (w175595 (p η 1)) (-(u + w)) * w204303 M τ (w175595 (p η 2)) (x + w) *
          w204303 M τ (w175595 (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using v040221 (g := g) h
  choose N hN using v485831 h
  let f : v574918 g → (w613553 g → Fin 2) → v574918 g := fun a η => a + -s + (q : ℤ) • v229546 η
  refine ⟨fun η => N (v657442 (-s) (v229546 η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (w687689 hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • w684624 (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← w755921 (show 0 < q by omega)]
  change _ * (w204303 _ τ (f a η) _ * w204303 _ τ (f b η) _ * w204303 _ τ (f c η) _ * w204303 _ τ (f d η) _) = _ * (w204303 _ τ (w175595 (C (-f c η))) _ *
    w204303 _ τ (w175595 (C (-f d η))) _ * w204303 _ τ (w175595 (C (f a η))) _ * w204303 _ τ (w175595 (C (-f b η))) _)
  rw [← w986420 _ _ (f b η), ← w986420 _ _ (f c η), ← w986420 _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    w201544, w060525]
  simp only [Int.cast_add, add_div, w958366]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev w462872 {R : Type} (Y : w613553 (g + r) → R) : w613553 g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev v641011 {R : Type} (Y : w613553 (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev v665522 {R : Type} (Y : w613553 (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem w593513 (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem w885038 (X Y : w613553 (g + r) → ℂ) :
    v407895 (J _ ℤ) X Y = v407895 (J _ ℤ) (w462872 X) (w462872 Y) + (v665522 X ⬝ᵥ v641011 Y - v641011 X ⬝ᵥ v665522 Y) := by
  rw [w825177, w825177, w593513, w593513]
  change -(w462872 X ∘ .inl ⬝ᵥ w462872 Y ∘ .inr + _) + (w462872 X ∘ .inr ⬝ᵥ w462872 Y ∘ .inl + _) = _
  ring
def w782478 (T : w300491 (g + r)) (Y : w613553 (g + r) → ℂ) : ℂ :=
  w385834 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (w462872 Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ v665522 Y)) *
    ex (v665522 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ v665522 Y - v641011 Y) / 2)
theorem w774171 {T : w300491 (g + r)} (h : T.IsSymm) (Y : w613553 (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = w684624 n - w462872 Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -v665522 Y) :
    w782478 T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [w782478, w734081, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => w593513 _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← w958366, w593513 (U n), w593513 (U n), w593513 (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ w462872 Y ∘ .inl + _) + (w462872 Y ∘ .inr ⬝ᵥ w462872 Y ∘ .inl + _) / 2)
  generalize w684624 n - w462872 Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem w949334 (T : w300491 (g + r)) (Y : w613553 (g + r) → ℂ) : w782478 T (-Y) = w782478 T Y := by
  rw [w782478, w782478, show w462872 (-Y) = -w462872 Y from rfl, show v665522 (-Y) = -v665522 Y from rfl, show v641011 (-Y) = -v641011 Y from rfl, mulVec_neg,
    mulVec_neg, w932225, ← neg_sub', neg_dotProduct_neg]
theorem w049267 (T : w300491 (g + r)) {Y : w613553 (g + r) → ℂ} (h : v665522 Y = 0) :
    w782478 T Y = w864701 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (w462872 Y) := by
  simp [w782478, h, w368974, w287139]
theorem w009028 (T : w300491 (g + r)) (Y : w613553 (g + r) → ℂ) {D : w613553 (g + r) → ℂ} {n : v574918 g} (h1 : w462872 D = w684624 n) (h2 : v665522 D = 0) :
    w782478 T (Y + D) = ex (v458770 n / 2 + v407895 (J _ ℤ) D Y / 2) * w782478 T Y := by
  rw [w782478, w782478, show w462872 (Y + D) = w462872 Y + w462872 D from rfl, show v665522 (Y + D) = v665522 Y + v665522 D from rfl,
    show v641011 (Y + D) = v641011 Y + v641011 D from rfl, w885038, h1, h2, add_zero, w092796, mul_right_comm, mul_comm (w385834 _ _ _), ← mul_assoc]
  simp only [← w958366, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (v641011 D)]
  congr 2; ring
section
variable {T : w300491 (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ w499241 g) {H : v574918 g → w613553 (g + r) → ℂ}
  (h1 : ∀ m, w462872 (H m) = w684624 m) (h2 : ∀ m, v665522 (H m) = 0) (h3 : ∀ m, v641011 (H m) = 0)
include h1 h2 h3
theorem w386882 (Y : w613553 (g + r) → ℂ) (m : v574918 g) : w782478 T (Y + (2 : ℂ)⁻¹ • H m) =
    w385834 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (w462872 Y + (2 : ℂ)⁻¹ • w684624 m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ v665522 Y)) *
    ex (v665522 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ v665522 Y - v641011 Y) / 2) := by
  rw [w782478, show w462872 (Y + (2 : ℂ)⁻¹ • H m) = w462872 Y + (2 : ℂ)⁻¹ • w462872 (H m) from rfl,
    show v665522 (Y + (2 : ℂ)⁻¹ • H m) = v665522 Y + (2 : ℂ)⁻¹ • v665522 (H m) from rfl,
    show v641011 (Y + (2 : ℂ)⁻¹ • H m) = v641011 Y + (2 : ℂ)⁻¹ • v641011 (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem w142444 (Y : w613553 (g + r) → ℂ) : ∃ m, w782478 T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (w667873 h _ _).imp fun m a => (w386882 h1 h2 h3 Y m).trans_ne (mul_ne_zero a (w714227 _))
theorem w347859 {a b c d y : w613553 (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (w782478 T a * w782478 T b * w782478 T c * w782478 T d) = ∑ m : w613553 g → Fin 2, ex (v407895 (J _ ℤ) y (H (v229546 m)) / 2) *
      (w782478 T (a + y + (2 : ℂ)⁻¹ • H (v229546 m)) * w782478 T (b + y + (2 : ℂ)⁻¹ • H (v229546 m)) * w782478 T (c + y + (2 : ℂ)⁻¹ • H (v229546 m)) *
        w782478 T (d + y + (2 : ℂ)⁻¹ • H (v229546 m))) := by
  have e1 : w462872 a + w462872 b + w462872 c + w462872 d + w462872 y + w462872 y = 0 := congrArg w462872 e
  have e2 : v665522 a + v665522 b + v665522 c + v665522 d + v665522 y + v665522 y = 0 := congrArg v665522 e
  have w694113 : v641011 a + v641011 b + v641011 c + v641011 d + v641011 y + v641011 y = 0 := congrArg v641011 e
  have x1 : ∀ x, w462872 (x + y) = w462872 x + w462872 y := fun _ => rfl
  have w838305 : ∀ x, v665522 (x + y) = v665522 x + v665522 y := fun _ => rfl
  have w862646 : ∀ x, v641011 (x + y) = v641011 x + v641011 y := fun _ => rfl
  simp only [w386882 h1 h2 h3, w885038, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, w838305, w862646, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [w782478]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := w687689 h e1 (p := -(Z *ᵥ v665522 a)) (q := -(Z *ᵥ v665522 b)) (s := -(Z *ᵥ v665522 c)) (t := -(Z *ᵥ v665522 d)) (w := -(Z *ᵥ v665522 y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (w763089 e2 (a' := W *ᵥ v665522 a - v641011 a) (b' := W *ᵥ v665522 b - v641011 b) (c' := W *ᵥ v665522 c - v641011 c)
    (d' := W *ᵥ v665522 d - v641011 d) (p' := W *ᵥ v665522 y - v641011 y) (by linear_combination w - w694113))
  simp only [add_div, w958366] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end w228282.w954241
