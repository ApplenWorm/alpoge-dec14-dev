import P.M96394
import P.M35441

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex w810138.w994896
variable {g : ℕ}

theorem w410411 (τ : w300491 g) (y : w613553 g → ℝ) : w309952 τ y = w864701 τ (v054026 y) := by
  unfold w309952 w864701 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, w252276, v054026, sub_eq_add_neg, neg_div]

theorem w985424 (x y : w613553 g → ℝ) : (w230523.v407895 (-J (Fin g) ℤ) x y : ℂ) = -v407895 (J (Fin g) ℤ) (v054026 x) (v054026 y) := by
  simp [w230523.v407895, v407895, dotProduct, mulVec, w899086, v054026, -Fintype.sum_sum_type]

theorem w497015 (x y : w613553 g → ℝ) : v054026 (x + y) = v054026 x + v054026 y := funext fun _ => ofReal_add _ _

theorem w911380 (τ : w300491 g) (q p : w613553 g → ℝ) : w230523.w062698 (-J (Fin g) ℤ) q (w309952 τ) p =
    ex (-v407895 (J (Fin g) ℤ) (v054026 q) (v054026 p) / 2) * w864701 τ (v054026 p + v054026 q) := by
  rw [w230523.w062698, w410411, w497015, ← w985424, w230523.w221971, ex, ofReal_div, ofReal_ofNat]

theorem v560712 (l1 : v804937) : v634011 := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (w410411 τ)]
    exact (w689125 h).1.comp (by unfold v054026; fun_prop)
  have sq : ∀ v, v708981 (w040329 τ) *ᵥ v708981 (w040329 τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (w230523.w142498 (-J (Fin g) ℤ) (-w040329 τ) w : ℂ) = v407895 (J (Fin g) ℤ) (v708981 (w040329 τ) *ᵥ v054026 w) (v054026 w) := by
    rw [w230523.w142498, w985424, ← w647910, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), w201544]
    simp
  have e2 : ∀ t : ℂ, v054026 (w230523.v015092 (-w040329 τ) t w) = t • ((1 / 2 : ℂ) • v054026 w + (I / 2) • v708981 (w040329 τ) *ᵥ v054026 w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • v054026 w + (-I / 2) • v708981 (w040329 τ) *ᵥ v054026 w) := fun t => by
    rw [w647910, w230523.v015092, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [v054026] <;> ring
  have w694113 : ∀ s : ℂ, w994896.v050344 (J (Fin g) ℤ) (w864701 τ) (s • ((1 / 2 : ℂ) • v054026 w + (-I / 2) • v708981 (w040329 τ) *ᵥ v054026 w)) := by
    intro s
    obtain ⟨v, w573381⟩ := (w104985 l1 h (s • ((1 / 2 : ℂ) • v054026 w + (-I / 2) • v708981 (w040329 τ) *ᵥ v054026 w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact w573381 ▸ w695677 h.1 v
  generalize v708981 (w040329 τ) *ᵥ v054026 w = v at e1 e2 w694113
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-v407895 (J (Fin g) ℤ) (v054026 q) ((1 / 2 : ℂ) • v054026 w + (I / 2) • v) / 2))
    by fun_prop).mul ((w689125 h).2 (v054026 q) ((1 / 2 : ℂ) • v054026 w + (I / 2) • v)) using 2
  rename_i t
  rw [w911380, e2, add_comm _ (v054026 q), ← add_assoc, w694113, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [w537553, w830697, w201544, w163786, e1, ← mul_conj']
  have a := w911025.v473848 v v
  have b := w911025.v473848 (v054026 w) (v054026 w)
  have c := w911025.v473848 v (v054026 w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    v407895 (J (Fin g) ℤ) v (v054026 w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (w911025.v473848 (v054026 q) (v054026 w) - I * w911025.v473848 (v054026 q) v)

theorem w316107 (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← w958366, add_halves, w158689])

theorem w307556 (l1 : v804937) (base : w006228) (d1 : v634011) : w514288 := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : w613553 g → ℚ, w309952 τ (fun i => (y i : ℝ)) = w456816 τ y := fun y => by simp [w309952, w456816]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, w230523.v407895 (-J (Fin g) ℤ) ((-w040329 τ) *ᵥ x) y = x ⬝ᵥ w814766 τ *ᵥ y := fun x y => by
    rw [w814766, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, w230523.v407895,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = w093127 (-J (Fin g) ℤ) from rfl, map_neg, w879750, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (w814766 τ)ᵀ = w814766 τ from p.1, dotProduct_comm]
  · have : w230523.w062698 (-J (Fin g) ℤ) (w230523.w011396 a) (w309952 τ) = w344779 a • w309952 τ := funext fun p => by
      rw [w911380, show v054026 (w230523.w011396 a) = w684624 a from funext fun i => ofReal_intCast _, w177974, ← mul_assoc,
        mul_left_comm, ← w958366, neg_div, neg_add_cancel, w287139, mul_one, Pi.smul_apply, w410411, smul_eq_mul]
    rw [this, w344779, w951634]
    exact (w316107 _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [w410411, w410411, w864701, w864701, ← (Equiv.neg _).tsum_eq, show v054026 (-x) = -v054026 x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, w744651⟩ := B.w344779 τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 w744651 c hc ((val _).symm.trans (congrFun h0 _))

def v401834 (τ : w300491 g) (y : w613553 g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem w610616 (τ : w300491 g) (y : w613553 g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-v407895 (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ w684624 k - b ⬝ᵥ a / 2) * v401834 τ y (w684624 k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, v401834, ← w958366, e1, e2, w825177, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem w233349 (τ : w300491 g) (x y z w : w613553 g → ℂ) (a b c d : Fin g → ℂ) :
    v401834 τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      v401834 τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (v401834 τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      v401834 τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    v401834 τ x a * v401834 τ y b * (v401834 τ z c * v401834 τ w d) := by
  simp only [v401834, ← w958366]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w880236 {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def w007793 (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • w684624 (w007793 c)

theorem w016981 (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ w684624 m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, w001669 (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), w287139,
      w001669 (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, w252276, w007793]

theorem v720774 : v601280 := by
  intro g τ h
  refine ⟨fun c => ex ((w007793 (c ∘ .inl) ⬝ᵥ w007793 (c ∘ .inr) : ℤ) / 2), fun c => w316107 _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - w007793 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, w007793, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, w007793, ← forall_and] using h
  have S := w942234 h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((w880236 (S (v054026 x)) (S (v054026 y)) (S (v054026 z)) (S (v054026 w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [w410411]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : w613553 g → ℝ, v054026 ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • v054026 v := fun v => funext fun i => by simp [v054026]
  have c2 : ∀ u v : w613553 g → ℝ, v054026 (u - v) = v054026 u - v054026 v := fun u v => funext fun _ => ofReal_sub _ _
  have w915672 : ∀ β p, w230523.w062698 (-J (Fin g) ℤ) (w230523.w755921 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (w309952 τ) p =
      ∑' k, ex (hb β ⬝ᵥ w684624 k - hb β ⬝ᵥ hb α / 2) * v401834 τ (v054026 p) (w684624 k - hb α) := fun β p => by
    rw [w911380, show v054026 (w230523.w755921 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [v054026, w230523.w755921, w007793, w252276, div_eq_inv_mul], w864701, ← tsum_mul_left]
    simp only [w610616]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ w684624 k - hb β ⬝ᵥ hb α / 2) * v401834 τ y (w684624 k - hb α)‖ := fun β y => by
    simp only [← w610616]
    simpa only [norm_mul] using (S _).mul_left _
  have w905775 : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((w007793 β ⬝ᵥ w007793 α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ w684624 a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ w684624 b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ w684624 c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ w684624 d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ w684624 (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← w951634]
    simp only [← w958366, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [w915672, c1, c2, w497015]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (w880236 (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => w905775 β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, w016981 _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => w905775 β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (w001669 (b := 0) (w007793 β ⬝ᵥ a) (by
      simp only [ψ, ← w951634, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans w287139]
    refine congrArg₂ _ (by simp) ((w233349 τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end w810138.w645496
