import P.M65984
import P.M10181

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w243304.X
open Matrix w581521.L w581521.w397618 w581521.v169275 NumberField
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616)
theorem w653725 {F : ℕ → ℕ} (g : w399838.w265480 F) (f670928 : w240050.w612598) (w389817 : w399838.M.w343389 F) : w399838.M.w667309 (w399838.w733626 F) := by
  intro D M R sd lm w109547
  have ch := g.v157470 sd.1
  have lv := fun N => (w229411 D N).1
  let G := (fun γ : w473129 D.n => γ.1 ^ 1) '' D.w499190 M
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ F (F R) ∧ ∀ (A : Type) [CommRing A] W, (∀ g ∈ w470140 A '' G, Commute W g) →
      ∀ x, Commute W ((c : A) • ad D.L A x) := by
    refine ⟨(F R).factorial, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), g.v236714 (F R), fun A _ W h x => ?_⟩
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨s, c, q, r⟩ := w389817 D M R sd lm w109547 i
    choose! z hz using fun γ (m : γ ∈ s) => show ∃ z : ℤ, (z : ℚ) = (((F R).factorial : ℕ) : ℤ) * c γ by
      obtain ⟨w, e⟩ := Nat.dvd_factorial (c γ).pos ((w399838.K.v783589.w085240 _ _ (w399838.M.w718058 (q γ m).2)).2.2.2.2.2.2 _ rfl).1
      exact ⟨w * (c γ).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
    generalize (((F R).factorial : ℕ) : ℤ) = t at hz
    have : t • D.L.c i = ∑ γ ∈ s, z γ • γ.1 := w096662 (by
      rw [map_zsmul, ← show ad D.L ℚ (Pi.single i 1) = w470140 ℚ (D.L.c i) by simp [ad, Pi.single_apply], r, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun γ m => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ t, ← Int.cast_smul_eq_zsmul ℚ (z γ), hz γ m, smul_smul]; rfl)
    rw [smul_comm, Int.cast_smul_eq_zsmul, show t • (D.L.c i).map Int.cast = _ from (map_zsmul (w470140 A) t _).symm, this, map_sum]
    refine (Commute.sum_right _ _ _ fun γ m => ?_).smul_right _
    rw [map_zsmul]
    exact (h _ ⟨_, ⟨γ, (q γ m).1, pow_one _⟩, rfl⟩).smul_right _
  have c2 := w399838.M.w080292 g (show w399838.w524132 (F R) from ch.1.trans ch.2.1) (sd.2.1.1.trans ch.2.1) (E := w825663 D.L ℤ) (w399838.M.w050323 g sd)
  replace c2 : ((w825663 D.L ℤ).det * c).natAbs ≤ w399838.w733626 F R := (Int.natAbs_mul _ _).trans_le ((g.mul (F (F (F R))) c2).trans (by omega))
  have κ : ∀ (A : Type) [CommRing A], (w825663 D.L A).det = ((w825663 D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (w825663 D.L ℤ)).symm
  replace c0 : (w825663 D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => w084195 (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, c2, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', w807418⟩ _ _ w w684624 => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, w470140 ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (w807418 a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, w470140 ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (w807418 b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : w427199 D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (w470140 A (u N)) →
      Commute π (w470140 A Δ') → (∀ γ ∈ D.w499190 M, Commute π (w470140 A γ.1) ∧ ∃ d d' : w473129 D.n, w470140 A ((d⁻¹ * γ ^ 1).1 - 1) * π = 0 ∧ w430843 d' * δ = δ * w430843 d ∧
        w470140 A (u N * d.1 - d'.1 * u N) * π = 0) → w470140 A (((w825663 D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π w314287 z p1 p2 w042049 h => by
    have j : ∀ {Δ Δ' δ β}, w470140 ℚ Δ = p ^ i • δ → w470140 ℚ Δ' = p ^ i • β → δ * β = (1 : w427199 D.n ℚ) → w470140 A Δ * w470140 A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from w096662 (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := v537254 (hc A) (w574029 w w314287 z).2 (w574029 w w314287 z).1 (j d1 d2 b') (j d2 d1 b) (v072991 fun x => congrArg _ (w096662 (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← v620471, ← v620471, ← v481252,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, w945512 (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 w042049 (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, w694113⟩ := h γ m
        refine ⟨map_pow (w470140 A) _ _ ▸ c.pow_right 1, w470140 A d.1, w470140 A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at w694113⟩
        · have := congrArg (w470140 A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from w096662 (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N w314287 h => ?_, fun h j x x1 w838305 l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos w314287 (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, w694113⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, w668442 z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at w694113
      have := congrArg (w470140 (ZMod N')) (w096662 (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact w694113))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (w470140 _ _)] at this⟩
    rw [mul_one] at this
    choose Z w512847 using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (v676901 this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.w555095 N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (w512847 x y)
    have a2 := v676901 d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, w314287, h1, h2⟩ := proj f670928 D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) w314287.ne') p hp.one_lt.ne'
  obtain ⟨J, w513829⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : w427199 D.n v.V := ∑ k, (⟨_, v977017.w213143 v.V (h1 k).1⟩ : v.V) • w470140 _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (w470140 _ B : w427199 D.n _) = w470140 A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, v977017.w213143 v.V (h1 k).1⟩ • w470140 A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (v083616 (w470140 ℚ B)) → Commute (f.mapMatrix π) (w470140 _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, w932892 v D J α β → w470140 ℚ B = α - β → w470140 _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => v676901 (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (w075903 (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, w668442 z0 (w684624 _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show v083616 (p ^ i • β) = p ^ i • v083616 β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (w619373 γ).1 ((w229411 D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, w694113⟩ := h J γ a
        rw [one_mul] at w694113
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ w694113 (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (v676901 this a b))
  choose Z w512847 using (w.w555095 (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (w513829 ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x w838305] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (v676901 d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (w512847 l b)
  obtain ⟨ε, w560602⟩ := Int.dvd_natAbs.2 (dvd_refl ((w825663 D.L ℤ).det * c))
  have w531508 := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, w560602] at w531508
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (v974137.T.inv_mem' _ (v885041 hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at w531508 ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [w513829, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * w531508 + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end w581521.w243304.X
