import Mathlib
import P.M39599

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix

section w886374
variable (O : ValuationSubring ℂ)

theorem w397597 {L : ℂ} (w262360 : L ≠ 0) (hL : L ∈ O) {x y : ℂ} (hx : (x - 1) / L ∈ O)
    (hy : (y - 1) / L ∈ O) : (x * y - 1) / L ∈ O := by
  have e : (x * y - 1) / L = (x - 1) / L * ((y - 1) / L) * L + (x - 1) / L + (y - 1) / L := by
    field_simp; ring
  rw [e]; exact add_mem (add_mem (mul_mem (mul_mem hx hy) hL) hx) hy

theorem w473232 {L : ℂ} (w262360 : L ≠ 0) (hL : L ∈ O) (hni : ∀ c ∈ O, L * c ≠ 1) {x : ℂ}
    (hx : (x - 1) / L ∈ O) : (x⁻¹ - 1) / L ∈ O := by
  have hxa : x = 1 + L * ((x - 1) / L) := by field_simp; ring
  have w726451 : x ∈ O := by rw [hxa]; exact add_mem (one_mem _) (mul_mem hL hx)
  let t : O := ⟨-(L * ((x - 1) / L)), neg_mem (mul_mem hL hx)⟩
  have w482155 : t ∈ nonunits O := by
    intro ht
    obtain ⟨s, hs⟩ := ht.exists_right_inv
    have e : -(L * ((x - 1) / L)) * (s : ℂ) = 1 := congrArg Subtype.val hs
    exact hni (-((x - 1) / L * s)) (neg_mem (mul_mem hx s.2)) (by linear_combination e)
  obtain ⟨w, hw⟩ := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits t w482155).exists_right_inv
  have e : (1 - -(L * ((x - 1) / L))) * (w : ℂ) = 1 := congrArg Subtype.val hw
  have w322756 : L * ((x - 1) / L) = x - 1 := mul_div_cancel₀ _ w262360
  have hw' : x * (w : ℂ) = 1 := by linear_combination e - (w : ℂ) * w322756
  have x0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hw'
  have w596062 : x⁻¹ = w := (eq_inv_of_mul_eq_one_right hw').symm
  have e2 : (x⁻¹ - 1) / L = -((x - 1) / L * x⁻¹) := by field_simp; ring
  rw [e2, w596062]; exact neg_mem (mul_mem hx w.2)

theorem w611134 (l : ℕ) (w308160 : (l : ℂ) ≠ 0) (hl : (l : ℂ) ∈ O) (hni : ∀ c ∈ O, (l : ℂ) * c ≠ 1)
    (hq : ∀ q : ℕ, q.Prime → q ≠ l → (q : ℂ)⁻¹ ∈ O) {x : ℂ} (hx : (x - 1) / (l : ℂ) ^ 2 ∈ O)
    (q : ℕ) (qp : q.Prime) (h : x ^ q = 1) : x = 1 := by
  by_contra w713276
  have w262360 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 w308160
  set a := (x - 1) / (l : ℂ) ^ 2 with ha
  have hxa : x = 1 + (l : ℂ) ^ 2 * a := by rw [ha]; field_simp; ring
  have w726451 : x ∈ O := by rw [hxa]; exact add_mem (one_mem _) (mul_mem (pow_mem hl 2) hx)
  have w281695 : (∑ k ∈ Finset.range q, x ^ k) = 0 := by
    have := geom_sum_mul x q
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 w713276)
  set S := ∑ k ∈ Finset.range q, ∑ i ∈ Finset.range k, x ^ i with hS
  have w502199 : S ∈ O := sum_mem fun k _ => sum_mem fun i _ => pow_mem w726451 i
  have e : (∑ k ∈ Finset.range q, x ^ k) = (q : ℂ) + (x - 1) * S := by
    rw [hS, Finset.mul_sum]
    rw [show (q : ℂ) = ∑ k ∈ Finset.range q, (1 : ℂ) by simp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, geom_sum_mul]; ring
  rw [e] at w281695
  have w010760 : (q : ℂ) + (l : ℂ) ^ 2 * a * S = 0 := by rw [← w281695, hxa]; ring
  by_cases w329053 : q = l
  · subst w329053
    have h1 : (q : ℂ) * (1 + q * a * S) = 0 := by linear_combination w010760
    have h2 : 1 + (q : ℂ) * a * S = 0 := (mul_eq_zero.1 h1).resolve_left w308160
    exact hni (-(a * S)) (neg_mem (mul_mem hx w502199)) (by linear_combination (-1 : ℂ) * h2)
  · have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast qp.ne_zero
    have w094685 : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ q0
    exact hni (-((l : ℂ) * a * S * (q : ℂ)⁻¹))
      (neg_mem (mul_mem (mul_mem (mul_mem hl hx) w502199) (hq q qp w329053)))
      (by linear_combination (-(q : ℂ)⁻¹) * w010760 + w094685)

theorem w116946 {n : ℕ} (L : ℂ) (w262360 : L ≠ 0) (G : w427199 n ℂ) (hG : ∀ i j, (G - 1) i j / L ∈ O) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ G) : (μ - 1) / L ∈ O := by
  let B : Matrix (Fin n) (Fin n) O := fun i j => ⟨(G - 1) i j / L, hG i j⟩
  have hB : B.map (algebraMap O ℂ) = L⁻¹ • (G - 1) := by
    ext i j
    show (G - 1) i j / L = L⁻¹ * (G - 1) i j
    rw [div_eq_inv_mul]
  have hs : (μ - 1) / L ∈ spectrum ℂ (L⁻¹ • (G - 1)) := by
    rw [spectrum.mem_iff] at hμ ⊢
    intro hu; apply hμ
    have e : algebraMap ℂ (w427199 n ℂ) μ - G =
        algebraMap ℂ (w427199 n ℂ) L * (algebraMap ℂ (w427199 n ℂ) ((μ - 1) / L) - L⁻¹ • (G - 1)) := by
      rw [mul_sub, ← map_mul, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ w262360, one_smul,
        mul_div_cancel₀ _ w262360, map_sub, map_one]
      abel
    rw [e]
    exact ((IsUnit.mk0 L w262360).map (algebraMap ℂ (w427199 n ℂ))).mul hu
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hB, Matrix.charpoly_map] at hs
  have hi : IsIntegral O ((μ - 1) / L) :=
    ⟨B.charpoly, B.charpoly_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hs⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]; exact y.2

theorem w755462 {n : ℕ} (l : ℕ) (w308160 : (l : ℂ) ≠ 0) (hl : (l : ℂ) ∈ O) (hni : ∀ c ∈ O, (l : ℂ) * c ≠ 1)
    (hq : ∀ q : ℕ, q.Prime → q ≠ l → (q : ℂ)⁻¹ ∈ O) (G : w427199 n ℂ)
    (hG : ∀ i j, (G - 1) i j / (l : ℂ) ^ 2 ∈ O) : w447817 G := by
  have w262360 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 w308160
  have hL : (l : ℂ) ^ 2 ∈ O := pow_mem hl 2
  have w262130 : ∀ c ∈ O, (l : ℂ) ^ 2 * c ≠ 1 := fun c hc e =>
    hni ((l : ℂ) * c) (mul_mem hl hc) (by rw [← e]; ring)
  let H : Subgroup ℂˣ :=
    { carrier := {u | ((u : ℂ) - 1) / (l : ℂ) ^ 2 ∈ O ∧ ((u : ℂ)⁻¹ - 1) / (l : ℂ) ^ 2 ∈ O}
      one_mem' := by simp
      mul_mem' := fun {u v} hu w573381 => ⟨by simpa using w397597 O w262360 hL hu.1 w573381.1,
        by simpa [mul_inv] using w397597 O w262360 hL w573381.2 hu.2⟩
      inv_mem' := fun {u} hu => ⟨by simpa using hu.2, by simpa using hu.1⟩ }
  have w005232 : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ G} ≤ H := by
    rw [Subgroup.closure_le]
    intro u hu
    have h1 := w116946 O _ w262360 G hG hu
    exact ⟨h1, w473232 O w262360 hL w262130 h1⟩
  intro z hz hfin
  have w059000 : z ∈ H := w005232 hz
  by_contra w922698
  have w012489 : orderOf z ≠ 0 := hfin.orderOf_pos.ne'
  have w802905 : orderOf z ≠ 1 := fun h => w922698 (orderOf_eq_one_iff.1 h)
  obtain ⟨q, qp, w146431⟩ := Nat.exists_prime_and_dvd w802905
  obtain ⟨w, hw⟩ : ∃ w, w = z ^ (orderOf z / q) := ⟨_, rfl⟩
  have wo : orderOf w = q := by rw [hw]; exact orderOf_pow_orderOf_div w012489 w146431
  have w649723 : w ∈ H := by rw [hw]; exact H.pow_mem w059000 _
  have w619114 : w ^ q = 1 := wo ▸ pow_orderOf_eq_one w
  have w247127 : (w : ℂ) = 1 := w611134 O l w308160 hl hni hq w649723.1 q qp
    (by rw [← Units.val_pow_eq_pow_val, w619114, Units.val_one])
  have : w = 1 := Units.ext w247127
  rw [this, orderOf_one] at wo
  exact qp.one_lt.ne wo
end w886374

theorem w442868 {n : ℕ} (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : w427199 n ℚ_[l])
    (hg : w209888.w732326 (‖(l : ℚ_[l])‖ ^ 2) (g - 1)) : w447817 (g.map i) := by
  have lp : l.Prime := Fact.out
  let f : ℤ_[l] →+* ℂ := i.comp PadicInt.Coe.ringHom
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast lp.ne_zero
  have fl : ∀ m : ℕ, f m = (m : ℂ) := fun m => map_natCast f m
  have w619113 : ∀ m : ℕ, IsUnit (m : ℤ_[l]) → (m : ℂ)⁻¹ ∈ O := by
    intro m hm
    obtain ⟨w, hw⟩ := (hm.map (f.codRestrict O.toSubring hO)).exists_right_inv
    have e : f m * (w : ℂ) = 1 := congrArg Subtype.val hw
    rw [fl] at e
    rw [(eq_inv_of_mul_eq_one_right e).symm]
    exact w.2
  refine w755462 O l w308160 (fl l ▸ hO l) ?_ ?_ _ ?_
  · intro c hc e
    have hu : IsUnit (f.codRestrict O.toSubring hO (l : ℤ_[l])) := by
      refine IsUnit.of_mul_eq_one (⟨c, hc⟩ : O.toSubring) ?_
      apply Subtype.ext
      show f (l : ℤ_[l]) * c = 1
      rw [fl]; exact e
    have h1 := PadicInt.isUnit_iff.1 (isUnit_of_map_unit _ _ hu)
    rw [PadicInt.norm_p] at h1
    have : (l : ℝ) = 1 := by simpa using h1
    exact lp.one_lt.ne' (by exact_mod_cast this)
  · intro q qp w329053
    apply w619113
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes lp qp).2 (Ne.symm w329053)
  · intro a b
    have w000584 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast lp.ne_zero)
    have hn : ‖(g - 1) a b / (l : ℚ_[l]) ^ 2‖ ≤ 1 := by
      rw [norm_div, norm_pow, div_le_one (pow_pos w000584 2)]
      exact hg a b
    have h1 := hO ⟨_, hn⟩
    have e : f ⟨_, hn⟩ = (g.map i - 1) a b / (l : ℂ) ^ 2 := by
      show i ((g - 1) a b / (l : ℚ_[l]) ^ 2) = _
      rw [map_div₀, map_pow, map_natCast]
      congr 1
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
      split_ifs <;> simp
    rw [← e]; exact h1

def w990775 (ν : AbsoluteValue ℂ ℝ) (w173738 : IsNonarchimedean ν) : ValuationSubring ℂ where
  carrier := {x | ν x ≤ 1}
  mul_mem' := fun {a b} (ha : ν a ≤ 1) (hb : ν b ≤ 1) => show ν (a * b) ≤ 1 by
    rw [map_mul]; exact mul_le_one₀ ha (ν.nonneg _) hb
  one_mem' := show ν 1 ≤ 1 by simp
  add_mem' := fun {a b} (ha : ν a ≤ 1) (hb : ν b ≤ 1) => show ν (a + b) ≤ 1 from
    (w173738 a b).trans (max_le ha hb)
  zero_mem' := show ν 0 ≤ 1 by simp
  neg_mem' := fun {a} (ha : ν a ≤ 1) => show ν (-a) ≤ 1 by rwa [map_neg_eq_map]
  mem_or_inv_mem' := fun x => by
    rcases le_total (ν x) 1 with h | h
    · exact Or.inl h
    · right; show ν x⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ h

theorem w352985 {n : ℕ} (l : ℕ) [Fact l.Prime] (v : w608183.v921748 l) (g : w427199 n ℂ)
    (hg : w608183.w779333 v.toVal (v.ν l ^ 2) (g - 1)) : w447817 g := by
  have lp : l.Prime := Fact.out
  have w110838 : v.ν (l : ℂ) = (l : ℝ)⁻¹ := by
    have := v.nm (l : ℚ_[l]); rw [map_natCast] at this; rw [this, Padic.norm_p]
  have w770535 : ∀ m : ℕ, ¬ l ∣ m → v.ν (m : ℂ) = 1 := by
    intro m h
    have e := v.nm (m : ℚ_[l]); rw [map_natCast] at e; rw [e]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd lp).2 h)
  have w000584 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast lp.pos)
  have w235494 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast lp.one_lt)
  have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast lp.ne_zero
  refine w755462 (w990775 v.ν v.w173738) l w308160 ?_ ?_ ?_ g ?_
  · show v.ν (l : ℂ) ≤ 1; rw [w110838]; exact w235494.le
  · intro c (hc : v.ν c ≤ 1) e
    have h1 := congrArg v.ν e
    rw [map_mul, w110838, map_one] at h1
    have : (l : ℝ)⁻¹ * v.ν c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right w000584.le hc) w235494
    linarith
  · intro q qp w329053
    show v.ν (q : ℂ)⁻¹ ≤ 1
    rw [map_inv₀, w770535 q (fun h => w329053 ((Nat.prime_dvd_prime_iff_eq lp qp).1 h).symm), inv_one]
  · intro a b
    show v.ν ((g - 1) a b / (l : ℂ) ^ 2) ≤ 1
    rw [map_div₀, map_pow, w110838, div_le_one (pow_pos w000584 2)]
    have := hg a b; rwa [w110838] at this

theorem w761166 (h3 : ∀ (n : ℕ) (g : w427199 n ℂ) (m : ℕ), IsUnit g → w447817 g → 0 < m →
    g ∈ Algebra.adjoin ℂ {g ^ m}) : v512523 :=
  fun n => ⟨fun l _ i g hg => w442868 l i g hg, fun l _ v g hg => w352985 l v g hg, fun g m => h3 n g m⟩


section w486089
open Polynomial

theorem w760811 (m : ℕ) (hm : 0 < m) (a : ℂ) (h0 : a ≠ 0) :
    ∀ e : ℕ, ∃ r : ℂ[X], (X - C a) ^ e ∣ r.comp (X ^ m) - X := by
  have w432456 : (X - C a) ∣ (X ^ m - C (a ^ m) : ℂ[X]) := by
    rw [dvd_iff_isRoot]; simp
  obtain ⟨w, hw⟩ := w432456
  have hwv : w.eval a = m * a ^ (m - 1) := by
    have := congrArg (fun p : ℂ[X] => (derivative p).eval a) hw
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, derivative_X,
      one_mul, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, sub_self, zero_mul, add_zero] at this
    exact this.symm
  have hwa : w.eval a ≠ 0 := by
    rw [hwv]; exact mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ h0)
  intro e
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨r, q, hq⟩ := ih
    refine ⟨r - C (q.eval a / w.eval a ^ e) * (X - C (a ^ m)) ^ e, ?_⟩
    have e1 : (r - C (q.eval a / w.eval a ^ e) * (X - C (a ^ m)) ^ e).comp (X ^ m) - X =
        (X - C a) ^ e * (q - C (q.eval a / w.eval a ^ e) * w ^ e) := by
      rw [sub_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, hw, mul_pow]
      linear_combination hq
    rw [e1, pow_succ]
    apply mul_dvd_mul_left
    rw [dvd_iff_isRoot]
    show eval a (q - C (q.eval a / w.eval a ^ e) * w ^ e) = 0
    rw [eval_sub, eval_mul, eval_C, eval_pow, div_mul_cancel₀ _ (pow_ne_zero e hwa), sub_self]

theorem w537120 (n : ℕ) (g : w427199 n ℂ) (m : ℕ) (hu : IsUnit g) (hn : w447817 g) (hm : 0 < m) :
    g ∈ Algebra.adjoin ℂ {g ^ m} := by
  classical
  have spec : ∀ a ∈ g.charpoly.roots.toFinset, a ∈ spectrum ℂ g := fun a ha => by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (mem_roots g.charpoly_monic.ne_zero).1 (Multiset.mem_toFinset.1 ha)
  have nz : ∀ a ∈ g.charpoly.roots.toFinset, a ≠ 0 := fun a ha h0 =>
    (spectrum.zero_mem_iff (R := ℂ)).1 (h0 ▸ spec a ha) hu
  have inj : ∀ a ∈ g.charpoly.roots.toFinset, ∀ b ∈ g.charpoly.roots.toFinset, a ^ m = b ^ m → a = b := by
    intro a ha b hb hab
    have hz : Units.mk0 a (nz a ha) * (Units.mk0 b (nz b hb))⁻¹ ∈
        Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g} :=
      mul_mem (Subgroup.subset_closure (spec a ha)) (inv_mem (Subgroup.subset_closure (spec b hb)))
    have w462571 : (Units.mk0 a (nz a ha) * (Units.mk0 b (nz b hb))⁻¹) ^ m = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_one, mul_pow, inv_pow, hab]
      exact mul_inv_cancel₀ (pow_ne_zero _ (nz b hb))
    have h1 := congrArg Units.val (hn _ hz (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, w462571⟩))
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one] at h1
    exact (mul_inv_eq_one₀ (nz b hb)).1 h1
  have loc : ∀ a ∈ g.charpoly.roots.toFinset, ∃ r : ℂ[X],
      (X - C a) ^ (g.charpoly.roots.count a) ∣ r.comp (X ^ m) - X :=
    fun a ha => w760811 m hm a (nz a ha) _
  choose! r hr using loc
  obtain ⟨p, hp⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := g.charpoly.roots.toFinset)
    (fun a => Ideal.span {X - C (a ^ m)}) (fun a => g.charpoly.roots.count a)
    (fun a _ => Ideal.prime_span_singleton_iff.2 (prime_X_sub_C _))
    (by
      intro a ha b hb hab h
      have h2 : X - C (a ^ m) ∈ Ideal.span {X - C (b ^ m)} := h ▸ Ideal.mem_span_singleton_self _
      rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at h2
      have h3 : b ^ m - a ^ m = 0 := by simpa using h2
      exact hab (inj a ha b hb (sub_eq_zero.1 h3).symm))
    (fun a => r a.1)
  have w157548 : ∀ a ∈ g.charpoly.roots.toFinset,
      (X - C a) ^ (g.charpoly.roots.count a) ∣ p.comp (X ^ m) - X := by
    intro a ha
    have h1 := hp a ha
    dsimp only at h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨t, ht⟩ := h1
    have h2 : p.comp (X ^ m) - (r a).comp (X ^ m) =
        (X ^ m - C (a ^ m)) ^ (g.charpoly.roots.count a) * t.comp (X ^ m) := by
      rw [← sub_comp, ht, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    have h3 : (X - C a) ∣ (X ^ m - C (a ^ m) : ℂ[X]) := by rw [dvd_iff_isRoot]; simp
    have h4 : (X - C a) ^ (g.charpoly.roots.count a) ∣ p.comp (X ^ m) - (r a).comp (X ^ m) := by
      rw [h2]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h3 _) _
    have := dvd_add h4 (hr a ha)
    rwa [sub_add_sub_cancel] at this
  have w728137 : g.charpoly ∣ p.comp (X ^ m) - X := by
    have e1 : g.charpoly = ∏ a ∈ g.charpoly.roots.toFinset, (X - C a) ^ (g.charpoly.roots.count a) := by
      rw [← Finset.prod_multiset_map_count]
      exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq g.charpoly_monic
        IsAlgClosed.card_roots_eq_natDegree).symm
    rw [e1]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) w157548
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow
  have hz : aeval g (p.comp (X ^ m) - X) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero w728137 (Matrix.aeval_self_charpoly g)
  rw [map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero] at hz
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, hz⟩
end w486089

theorem w340206 : v512523 := w761166 fun n g m => w537120 n g m

end w581521.w248003
