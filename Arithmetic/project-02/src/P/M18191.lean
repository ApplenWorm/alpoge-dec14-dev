import P.M98138
import P.M69865
import P.M39119

section

open w403962.w732699
namespace w595962

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : w340506 (Fin h)}

theorem w380170 (hW : w021954 W) (r₀ : r ≠ 0) :
    ∃ c : v892385 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → w340506 (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, w360844 1 (β j) (w498431 W) (A j) =
        ∑ b, w244397 (c b) * w244397 ((-r : ℤ) * w040172 (w680086 b) δ) * ∏ j,
          w360844 1 (β j - δ + w680086 b) (w498431 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (w280147 hW r₀).w833144
  have dense : DenseRange (w940000 : w882018 (Fin h) → w340506 (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.w515119.v887515
  have real (a : Fin (2 * r) → w340506 (Fin h)) :
    (r : ℂ) ^ h * ∏ i, w498431 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, w244397 (c b + w040172 (w680086 b) (∑ j, a j)) * ∏ i,
        w498431 W (a i + w680086 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold w244397 w040172
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (w940000 : w882018 (Fin h) → w340506 (Fin h)) w519803
    have sum : w940000 (∑ j, a j) = ∑ j, w940000 (a j) := map_sum ρ _ _
    have sub (u v) : w940000 (u - v) = w940000 u - w940000 v := map_sub ρ u v
    have form (u v : w882018 (Fin h)) :
      ((w126535 u v : ℚ) : ℂ) = w040172 (w940000 u) (w940000 v) := by
        rw [w397331, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, w610950, sum, w519803, w456299,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ w513829 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq w513829).symm
  have s₁ (A : J → w340506 (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, w513829]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => w498431 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    w498431 W (A j - B + (β j - δ) + w680086 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [w360844, Finset.prod_mul_distrib, ← w980224, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← w928827, ← w928827, ← w928827]
  congr 2
  let σ := LinearMap.mk₂ ℝ (w040172 : w340506 (Fin h) → _) w626434
    (fun t a b => w478646 a b t) w685715
    fun t a b => w844390 a b t
  have : ∑ j, σ (β j) (A j) + σ (w680086 b) ((r : ℝ) • -(B + δ)) = -r * σ
    (w680086 b) δ + ∑ j, σ (β j - δ + w680086 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, w513829]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def w324497 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ w340506 (Fin h) :=
  .mk' (v422919 k) fun a b => by rw [v422919, w340534, smul_add, v422919, v422919]

theorem w414211 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    v422919 (r * k) (k • l) = v422919 r l := by
  rw [v422919, ← natCast_zsmul, w896139, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), v422919]

theorem w485437 (l) : w512159 W κ k (-z) l = w512159 W κ k z (-l) := by
  rw [w512159, w512159, show v422919 k (-l) = -v422919 k l from map_neg
    (w324497 h k) l, w360844, w360844,
    ← w109532, neg_add, neg_neg, w925503, w684154,
      w684154, neg_neg, w925503]

namespace v377743

theorem v020430 (b : v377743 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * w512159 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.v066753 (x := v422919 (r * k) l) (w899225 (w545310 l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [w512159, show v422919 _ (l + k • p) = v422919 _ l + v422919 _ (k • p) from map_add
    (w324497 h _) _ _,
    w414211 k₀, w360844, w497796, zero_add]
  simpa [w922061] using e

theorem w076282 (b : v377743 r W κ R) (hW : w021954 W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → w340506 (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : v892385 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, w512159 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          w512159 W κ (r * k) (A i - B) (l i - d + k • w881019 c) ^ m i := by
  obtain ⟨c, hc⟩ := w380170 hW r₀
  let t := w324497 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : v892385 (Fin h) r) (i) :
    v422919 (r * k) (l i - d + k • w881019 c) = t (l i) - t d + w680086 c := by
    rw [w881204, ← map_sub, ← v422919,
      ← show t (k • w881019 c) = _ from w414211 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.w811787
      (w853369 a)
    (w899225 (w545310 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [w512159, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end v377743

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : w340506 (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem v129616.w395245 (h : v129616 R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem v129616.congr (h : v129616 R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : v129616 R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem w339712 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace v377743

theorem w548241 (b : v377743 r W κ R) (r₀ : r ≠ 0) :
    v129616 R (w512159 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.w873625 (pow_ne_zero 2 r₀)
      (w677266 ▸ w545310 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem w989169 (b : v377743 r W κ R) (hW : w021954 W) (hr : 2 ≤ r)
    (hx : v129616 R (w512159 W κ (r ^ 2) x) ν) (hz : ∀ l,
      w512159 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.w548241 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨w366876, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.v020430 r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.w076282 hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    w485437] at sum
  have := mul_mem
    (mul_mem (mul_mem (w339712 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem w049130 (b : v377743 r W κ R) (hW : w021954 W) (hr : 2 ≤ r)
    (hx : v129616 R (w512159 W κ (r ^ 2) x) ν)
      (hz : v129616 R (w512159 W κ (r ^ 2) z) ν') :
    ∃ ξ w005195, v129616 R (w512159 W κ (r ^ 2) (x + z)) ξ ∧
      v129616 R (w512159 W κ (r ^ 2) (x - z)) w005195 ∧
      ξ * w005195 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.w989169 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.w548241 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨w366876, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.w076282 hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, w485437, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      v703951 (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', w366876, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem w282636 (b : v377743 r W κ R) (hW : w021954 W) (hr : 2 ≤ r)
    (hz : v129616 R (w512159 W κ (r ^ 2) z) ν) (n : ℕ) :
    v129616 R (w512159 W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.w548241 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, w005195, g, g', e⟩ := b.w049130 hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have w366876 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / w005195 := by
      rw [div_eq_div_iff w366876 g'.1, e]
      ring
    exact g.congr w366876 (this ▸ h₀.w395245 g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.w395245 h₀.2.1)

theorem w648556 (b : v377743 r W κ R) (hW : w021954 W) (hr : 2 ≤ r)
    (hz : v129616 R (w512159 W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    w512159 W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.w282636 hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.v020430 s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.v020430 s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.w076282 hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      w512159 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        w512159 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, w512159, mul_comm (s + 1), w414211 s.add_one_ne_zero,
        w512159]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (w339712 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • w881019 a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (w881019 a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (w881019 a + p') - (p + (2 * s) • p'))) (by
          module), w485437, w485437]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have w366876 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem v257294 (b : v377743 r W κ R) (hW : w021954 W) (hr : 2 ≤ r) (z) :
    ∃ l, w512159 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.w515119.v930846 hW
    (hW.w515119.w360844 hW z) hW.w071314 fun e =>
    hW.w071314 (funext fun y =>
    by simpa [w360844, w232323] using congrFun e (y - z)))
  have w568087 : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : w498431 W y ≠ 0) : v129616 ⊤ (w512159 W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero w568087 (by rwa [v422919, w677266, smul_zero, w886934]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).w049130 hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end v377743

end w595962

end
