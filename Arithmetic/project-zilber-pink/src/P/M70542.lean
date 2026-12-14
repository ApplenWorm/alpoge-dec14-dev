import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Polynomial
variable {p : ℕ} {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V}

structure v583964 (p : ℕ) (ι : W →+* V) : Prop where
  hp : p.Prime
  w619158 : IsAdicComplete (Ideal.span {(p : W)}) W
  mem : ∀ w, (p : W) ∣ w ↔ ¬ IsUnit (ι w)
  loc : ∀ w, IsUnit (ι w) → IsUnit w
  res : ∀ x, ∃ w, ¬ IsUnit (x - ι w)
  inj : Function.Injective ι
theorem w491578 {R : Type} [CommRing R] (j : R →+* V) {f : R[X]} (m : f.Monic) {s : ℂ} (e : f.eval₂ (V.subtype.comp j) s = 0) :
    ∃ y : V, y = s := IsIntegrallyClosed.isIntegral_iff.1 ⟨f.map j, m.map j, (eval₂_map _ _ _).trans e⟩
namespace v583964
variable (h : v583964 p ι)
include h
theorem v791575 {w : W} (e : ¬ (p : W) ∣ w) : IsUnit w := h.loc w (not_not.1 fun z => e ((h.mem w).2 z))
theorem int {m : ℤ} (e : ¬ (p : ℤ) ∣ m) : IsUnit (m : W) := h.v791575 fun d => (h.mem 1).1 (by
  have : IsCoprime (p : W) m := by
    simpa using ((Nat.prime_iff_prime_int.1 h.hp).coprime_iff_not_dvd.2 e).map (Int.castRingHom W)
  exact (this.isUnit_of_dvd d).dvd) (by simp)
theorem inj' {a b : W} (e : (ι a : ℂ) = ι b) : a = b := h.inj (Subtype.ext e)
theorem v485831 {f : W[X]} (m : f.Monic) {s : ℂ} (e : f.eval₂ (V.subtype.comp ι) s = 0)
    (d : ∀ y : V, y = s → IsUnit (f.derivative.eval₂ ι y)) : ∃ w, (ι w : ℂ) = s := by
  obtain ⟨y, rfl⟩ := w491578 ι m e
  have e' : f.eval₂ ι y = 0 := Subtype.ext ((hom_eval₂ f ι V.subtype y).trans e)
  obtain ⟨w, hw⟩ := h.res y
  have t : ∀ g : W[X], g.eval₂ ι y - ι (g.eval w) ∈ IsLocalRing.maximalIdeal V := fun g => by
    rw [← eval₂_at_apply, eval₂_eq_eval_map, eval₂_eq_eval_map]
    exact Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ _) hw
  have := h.w619158
  obtain ⟨a, a1, a2⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : W)}) f m w
    (Ideal.mem_span_singleton.2 ((h.mem _).2 (by simpa [e'] using t f))) ((h.loc _ (not_not.1 fun z =>
      (by simpa using Ideal.add_mem _ (t f.derivative) z : _ ∈ IsLocalRing.maximalIdeal V) (d y rfl))).map _)
  refine ⟨a, congrArg _ (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map ι) ((eval_map _ _).trans e')
    (by rw [eval_map, eval₂_at_apply, a1, map_zero]) ?_ (by rw [derivative_map, eval_map]; exact d y rfl)).symm⟩
  simpa using Ideal.sub_mem (IsLocalRing.maximalIdeal V) hw ((h.mem _).1 (Ideal.mem_span_singleton.1 a2))
theorem v261820 (o : 2 < p) {s₀ d : W} {s : ℂ} (u : IsUnit s₀) (c : (p : W) ∣ d - s₀ ^ 2) (e : s ^ 2 = ι d) :
    ∃ w, (ι w : ℂ) = s ∧ ((p : W) ∣ w - s₀ ∨ (p : W) ∣ w + s₀) := by
  obtain ⟨w, rfl⟩ := h.v485831 (monic_X_pow_sub_C d two_ne_zero) (s := s) (by simp [e]) fun y z => by
    have : y ^ 2 = ι d := Subtype.ext (by simpa [z] using e)
    have : IsUnit y := (isUnit_pow_iff two_ne_zero).1 (by
      rw [this]; exact not_not.1 fun z => (h.mem _).1 (by simpa using ((h.mem d).2 z).sub c) ((u.pow 2).map ι))
    simpa using ⟨by simpa only [Int.cast_add, Int.cast_one, map_add, map_one] using
      (h.int (m := 1 + 1) fun z => by have := Int.le_of_dvd two_pos z; omega).map ι, this⟩
  refine ⟨w, rfl, by_contra fun z => ?_⟩
  rw [not_or] at z
  rw [← h.inj' (a := w ^ 2) (b := d) (by simpa using e), sq_sub_sq] at c
  exact (h.mem _).1 c (((h.v791575 z.2).mul (h.v791575 z.1)).map ι)
theorem zeta {σ : W →+* W} (l : ∀ x, σ x - x ^ p ∈ Ideal.span {(p : W)}) :
    ∃ ζ : Wˣ, σ ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1) := by
  have d : ∀ y : V, y ^ (p + 1) = 1 → IsUnit ((X ^ (p + 1) - C 1 : W[X]).derivative.eval₂ ι y) := fun y z => by
    simpa using ⟨by simpa using (h.int (m := p + 1) fun z => h.hp.one_lt.ne' (by
      exact_mod_cast Int.eq_one_of_dvd_one (by omega) ((dvd_add_right dvd_rfl).1 z))).map ι,
      (IsUnit.of_pow_eq_one z p.succ_ne_zero).pow p⟩
  have w022064 : ∀ a b : W, a ^ (p + 1) = 1 → b ^ (p + 1) = 1 → (p : W) ∣ a - b → a = b := fun a b x y z =>
    h.inj (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := (X ^ (p + 1) - C 1 : W[X]).map ι) (by simp [← map_pow, x])
      (by simp [← map_pow, y]) (map_sub ι a b ▸ (h.mem _).1 z) (by
        rw [derivative_map, eval_map]; exact d _ (by rw [← map_pow, x, map_one])))
  have r := Complex.isPrimitiveRoot_exp (p + 1) p.succ_ne_zero
  obtain ⟨w, hw⟩ := h.v485831 (monic_X_pow_sub_C 1 p.succ_ne_zero) (by simpa [sub_eq_zero] using r.pow_eq_one)
    fun y z => d y (Subtype.ext (by simpa [z] using r.pow_eq_one))
  have r' : IsPrimitiveRoot w (p + 1) := IsPrimitiveRoot.of_map_of_injective (f := V.subtype.comp ι)
    (by convert r using 1; simpa using hw) fun _ _ => h.inj'
  have w247127 := r'.pow_eq_one
  obtain ⟨ζ, rfl⟩ := IsUnit.of_pow_eq_one w247127 p.succ_ne_zero
  have r2 := IsPrimitiveRoot.coe_units_iff.1 r'
  refine ⟨ζ, (w022064 _ (ζ ^ p) (by rw [← map_pow, w247127, map_one]) (by rw [pow_right_comm, w247127, one_pow])
    (Ideal.mem_span_singleton.1 (l _))).trans (Units.eq_inv_of_mul_eq_one_right (pow_succ ζ.1 p ▸ w247127)),
    fun k z => h.v791575 fun c => z ?_⟩
  exact_mod_cast (r2.zpow_eq_one_iff_dvd k).1 (Units.ext (w022064 _ _ (by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast, r2.pow_eq_one]; simp) (one_pow _) c))
end v583964
theorem w735070 {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c, ∀ p (W : Type) [CommRing W] (V : ValuationSubring ℂ) (ι : W →+* V), v583964 p ι → c < p →
    ∃ w, (ι w : ℂ) = a := by
  obtain ⟨N, w314287, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  have w277002 : aeval (N • a) (minpoly ℤ (N • a)).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ (N • a))
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : IsIntegral ℤ (aeval (N • a) (minpoly ℤ (N • a)).derivative) :=
    adjoin_le_integralClosure i (aeval_mem_adjoin_singleton ℤ _)
  obtain ⟨d, d0, g, w656176, hg⟩ := bi.isAlgebraic.inv.exists_integral_multiple
  refine ⟨N.natAbs + d.natAbs, fun p W _ V ι h c => ?_⟩
  have un : ∀ m : ℤ, m ≠ 0 → m.natAbs < p → IsUnit (m : W) := fun m a b => h.int fun z =>
    a (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs z b)
  obtain ⟨w, hw⟩ := h.v485831 ((minpoly.monic i).map (Int.castRingHom W)) (s := N • a) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z => by
      obtain ⟨x, hx⟩ := w491578 (V := V) (Int.castRingHom V) w656176 (by rw [RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact hg)
      refine isUnit_of_mul_isUnit_left (y := x) ?_
      convert (un d d0 (by omega)).map ι using 1
      refine Subtype.ext ((map_mul V.subtype _ _).trans ?_)
      rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ), map_intCast]
      exact (congrArg₂ (fun s t => aeval s (minpoly ℤ (N • a)).derivative * t) z hx).trans (by
        rw [zsmul_eq_mul _ d, mul_left_comm, mul_inv_cancel₀ w277002, mul_one]; rfl)
  obtain ⟨u, hu⟩ := (un N w314287 (by omega)).exists_left_inv
  refine ⟨u * w, ?_⟩
  have := congrArg (fun x => (ι x : ℂ)) hu
  simp only [map_mul, map_intCast, map_one] at this
  push_cast at this
  rw [map_mul]; push_cast; rw [hw, zsmul_eq_mul, ← mul_assoc, this, one_mul]
theorem w548009 {Γ : Type} [Finite Γ] (o : Γ) (σ : W →+* W) (R : Subring (Γ → W)) (q : W) (c : ∀ w, σ w = w → ∃ m : ℤ, q ∣ w - m)
    (f : ∀ β ∈ R, ∀ γ, σ (β γ) = β γ) (s : ∀ γ ≠ o, ∃ β ∈ R, IsUnit (β o - β γ)) {z : W} (e : σ z = z) :
    ∃ β ∈ R, q ∣ β o - z ∧ ∀ γ ≠ o, q ∣ β γ - 1 := by
  classical
  have := Fintype.ofFinite Γ
  choose! b w747348 w583709 using s
  have : ∀ γ ≠ o, ∃ β ∈ R, q ∣ β o - 1 ∧ q ∣ β γ := fun γ g => by
    obtain ⟨v, w573381⟩ := (w583709 γ g).exists_right_inv
    obtain ⟨m, hm⟩ := c _ (f _ (w747348 γ g) γ)
    obtain ⟨k, hk⟩ := c v ((w583709 γ g).mul_left_cancel (by
      have := congrArg σ w573381
      rwa [map_mul, map_sub, f _ (w747348 γ g), f _ (w747348 γ g), map_one, ← w573381] at this))
    refine ⟨(b γ - m) * k, mul_mem (sub_mem (w747348 γ g) (intCast_mem R m)) (intCast_mem R k), ?_, hm.mul_right _⟩
    convert (hm.mul_right k).sub (hk.mul_left (b γ o - b γ γ)) using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.intCast_apply]; linear_combination w573381
  choose! β w704652 w113818 w553221 using this
  obtain ⟨m, hm⟩ := c z e
  refine ⟨1 + (m - 1) * ∏ γ ∈ Finset.univ.erase o, β γ, add_mem (one_mem R) (mul_mem (sub_mem (intCast_mem R m) (one_mem R))
    (prod_mem fun γ g => w704652 γ (Finset.ne_of_mem_erase g))), ?_, fun γ g => ?_⟩
  · have : q ∣ ∏ γ ∈ Finset.univ.erase o, β γ o - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod]
      exact Finset.prod_eq_one fun γ g => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w113818 γ (Finset.ne_of_mem_erase g)))
    convert (this.mul_left (m - 1)).sub hm using 1
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.intCast_apply, Pi.one_apply, Finset.prod_apply]; ring
  · simpa using ((w553221 γ g).trans (Finset.dvd_prod_of_mem (fun γ' => β γ' γ) (Finset.mem_erase.2 ⟨g, Finset.mem_univ _⟩))).mul_left _
theorem w993876 (hp : p.Prime) (l : V.valuation p < 1) {q : ℚ} (h : (q : ℂ) ∈ V) : q.den.Coprime p :=
  ((hp.coprime_iff_not_dvd).2 fun ⟨r, e⟩ => by
    obtain ⟨a, b, c⟩ : IsCoprime (q.num : V) q.den := by simpa using q.isCoprime_num_den.map (Int.castRingHom V)
    have : (q.num : V) = ⟨q, h⟩ * q.den := Subtype.ext (by push_cast; exact_mod_cast q.mul_den_eq_num.symm)
    refine l.ne ((V.valuation_eq_one_iff (p : V)).1 (.of_mul_eq_one ((a * ⟨q, h⟩ + b) * r) ?_))
    rw [this, e] at c; push_cast at c; linear_combination c).symm

end w581521.w556393.w570399
