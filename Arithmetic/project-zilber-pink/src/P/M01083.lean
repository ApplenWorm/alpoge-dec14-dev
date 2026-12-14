import P.M35441
import P.M00896
set_option autoImplicit false

noncomputable section
namespace w810138.w954241
open Matrix Complex w810138.w994896 w810138.w527224
variable {g : ℕ}

theorem w763089 {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem w316107 : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem w737163 (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : w613553 g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [w001669 (b := 0) r (by rw [hr]; push_cast; ring), w287139]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [w001669 (b := 1 / 2) r (by rw [hr]; push_cast; ring), w316107]; norm_num

abbrev w700015 (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem w989818 {τ : w300491 g} (h : τ ∈ w499241 g) (a b c d : w613553 g → ℂ) :
    HasSum (fun n : w700015 g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (w864701 τ a * w864701 τ b * w864701 τ c * w864701 τ d) :=
  have s := w942234 h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have w624511 := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) w624511.of_norm).mul (t d) (w624511.mul_norm (s d)).of_norm

def E (τ : w300491 g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem w404077 {τ : w300491 g} (h : τ ∈ w499241 g) {a b c d y : w613553 g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (w864701 τ a * w864701 τ b * w864701 τ c * w864701 τ d) = ∑ m : w613553 g → Fin 2, ex (v407895 (J (Fin g) ℤ) y (w684624 (v229546 m)) / 2) *
      (w864701 τ (a + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) * w864701 τ (b + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) *
        w864701 τ (c + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) * w864701 τ (d + y + (2 : ℂ)⁻¹ • w684624 (v229546 m))) := by
  let q : w700015 g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have w136914 : Function.Involutive fun k : w700015 g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : w700015 g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((w136914.toPerm _).hasSum_iff.2 ((w989818 h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (w989818 h (a + y + (2 : ℂ)⁻¹ • w684624 (v229546 m))
    (b + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (c + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) (d + y + (2 : ℂ)⁻¹ • w684624 (v229546 m))).mul_left
      (ex (v407895 (J (Fin g) ℤ) y (w684624 (v229546 m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (w613553 g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (w684624 k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((w737163 (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), w684624 k - (x + y ∘ .inr + A α) = w684624 (k - r) - x + (w684624 r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have w694113 : w684624 (k - r) - a ∘ .inr + (w684624 (l - r) - b ∘ .inr) + (w684624 (n - r) - c ∘ .inr) + (w684624 (o - r) - d ∘ .inr) +
        (w684624 r - y ∘ .inr - A α) + (w684624 r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have w838305 := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, w252276, Pi.zero_apply] at w838305 ⊢
      push_cast at x ⊢
      linear_combination x - w838305
    have r1 := w763089 w694113 (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) w694113)
    have r2 := w763089 w694113 e1
    have w080042 := w763089 e2 e1
    have w773159 := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← w958366, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at w773159 ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - w080042 / 2 - w773159 / 2
  · have x1 : ∀ x : w613553 g → ℂ, (x + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have w838305 : ∀ x : w613553 g → ℂ, (x + y + (2 : ℂ)⁻¹ • w684624 (v229546 m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have w862646 : v407895 (J (Fin g) ℤ) y (w684624 (v229546 m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [w825177, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, w252276, v229546]; ring
    have w023185 : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (w684624 k + w684624 l + w684624 n + w684624 o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, w252276, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← w958366, F, E, x1, w838305, w862646, w023185, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem w453581 (τ : w300491 g) (y : w613553 g → ℂ) : w864701 τ (-y) = w864701 τ y := by
  rw [w864701, w864701, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem w447723 (τ : w300491 g) (a : v574918 g) (N : ℚ) : (w456816 τ fun i => (a i : ℚ) / N) = w864701 τ ((N : ℂ)⁻¹ • w684624 a) := by
  rw [w416130]; congr 1; funext i; simp [w252276, div_eq_inv_mul]
theorem w060525 (a b : v574918 g) : v407895 (J (Fin g) ℤ) (w684624 a) (w684624 b) = v657442 a b := by rw [v407895, w313727, w951634, v657442]
theorem w524863 (τ : w300491 g) (a n : v574918 g) {N : ℤ} (h : N ≠ 0) : (w456816 τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (v458770 n / 2 + v657442 n a / (2 * N)) * w456816 τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [w447723, w447723, map_add, w959317, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, w177974, w994896.w344779, w951634, w163786,
    w060525, ← w958366]
  congr 2
  congr 1
  field_simp

theorem w558434 : w777587 := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, w259060 h τ a = w864701 τ ((2 * h : ℂ)⁻¹ • w684624 a) := fun a => (w447723 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : v574918 g, (2 * h : ℂ)⁻¹ • w684624 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • w684624 a + (2 : ℂ)⁻¹ • w684624 m := fun a m => by
    rw [map_add, w959317, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [w977481, w287139], fun a b => by simp only [w977481, ← w958366]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, w453581], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [w977481, ← w316107]; congr 1; push_cast; field_simp; norm_num
  · have := w524863 τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [w259060, this, w977481]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [w404077 hτ (y := (2 * h : ℂ)⁻¹ • w684624 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [w201544, w060525, w977481]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • w684624 a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (w235055 hτ)
    replace hp : w864701 τ p ≠ 0 := hp
    have w464246 := fun p => ((w689125 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (w464246 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (w464246 p) (fun t _ => by
      have := w404077 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, w453581, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end w810138.w954241
