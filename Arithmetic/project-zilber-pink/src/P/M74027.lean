import P.M92253
import P.M32274
import P.M84421
import P.M72858
import P.M29623
import P.M12715
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w783182
open Matrix w581521.L w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v836415)

section
variable {n : ℕ} {L : w148367 n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev v760515 : w427199 n ℤ →+* w427199 n R := (Int.castRingHom R).mapMatrix
theorem w396084 (i : Fin n) : ad L R (Pi.single i 1) = v760515 R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem w600122 (f : R →+* R') (a : w295602 n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem w076221 (f : R →+* R') (A : w427199 n ℤ) : f.mapMatrix (v760515 R A) = v760515 R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem w003897 [CharZero R] : Function.Injective (v760515 R : w427199 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem w792690 {N : ℕ} {A B : w427199 n ℤ} (h : (N : R) = 0) (c : w217210 N A B) : v760515 R A = v760515 R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem w737859 {x : w295602 n R} (h : ad L R x = 0) : (w825663 L ℤ).det • x = 0 := by
  have k : w825663 L R *ᵥ x = 0 := funext fun i => by
    have := w891079 (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (w825663 L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (w825663 L ℤ) : ((w825663 L ℤ).det : R) = (w825663 L R).det)]

theorem v537254 {u u' Δ Δ' : w427199 n ℤ} {P : w427199 n R} {t c : ℤ} {S : Set (w427199 n ℤ)} (h1 : v760515 R (u * u') = v760515 R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, v760515 R (u * ad L ℤ a) = v760515 R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : v760515 R u * P = P * v760515 R u) (pd : v760515 R Δ * P = P * v760515 R Δ) (pd' : v760515 R Δ' * P = P * v760515 R Δ')
    (pc : ∀ i, v760515 R (L.c i) * P = P * v760515 R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ v760515 R g * P = v760515 R 1 * P ∧ Δ' * d' = d * Δ' ∧ v760515 R (u * d) * P = v760515 R (d' * u) * P) :
    v760515 R ((c * t * t * (w825663 L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : v760515 R Δ' * v760515 R u * P = P * v760515 R Δ' * v760515 R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, v760515 R Δ' * v760515 R u * v760515 R G * P = v760515 R G * (v760515 R Δ' * v760515 R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (v760515 R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) v760515 R Δ' * v760515 R u * v760515 R d * a + v760515 R Δ' * e + b * (v760515 R u * P) + v760515 R d * w -
        v760515 R d * a * (v760515 R Δ' * v760515 R u) - v760515 R d * v760515 R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [w605519, mulVec_mulVec, pa, ← mulVec_mulVec, w605519 z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (v760515 R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : v760515 R u * P * v760515 R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : v760515 R (t • u - Δ) * P = P * v760515 R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (v760515 R) (hd (Pi.single i 1))
  rw [w396084, show v760515 ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • v760515 R (ad L ℤ (u *ᵥ Pi.single i 1)) - v760515 R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize v760515 R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize v760515 R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (v760515 R Δ * a * v760515 R u') - (c * t) • (h2 * (v760515 R u * v760515 R (L.c i) * P * v760515 R u')) -
      (c * t * t * t) • (b * (P * v760515 R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (v760515 R Δ' * v760515 R u * P * v760515 R u')) +
      c • (A₂ * h2 * (v760515 R u * P * v760515 R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← w758509, ← w550753, ← smul_mulVec, ← sub_mulVec, w600122, ← pb, w945512, ← map_zsmul] at g
  have := congrFun (w737859 g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : w427199 n R) :
    P ∈ Submodule.span R (v760515 R '' {z | ∀ C, v760515 R C * P = P * v760515 R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • v760515 R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • v760515 R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (v760515 R '' {z | ∀ C, v760515 R C * P = P * v760515 R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : w063846}
theorem w395834 (w389817 : w343389) {M e : ℕ} (M0 : 0 < M) (w654583 : 3 ∣ M) (e0 : 0 < e) (t : D.v970510 ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.w499190 M, G = (γ ^ e).1} := by
  let ι : w427199 D.n ℤ →ₗ[ℤ] w427199 D.n ℚ := (v760515 ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.w499190 M, G = (γ ^ e).1}) := fun i => by
    have := w389817 D M M0 w654583 t (Pi.single i 1)
    rw [w396084] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := w240050.w725738.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 w654583).trans ((((w229411 D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (v760515 ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← w003897 (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem v708981 {n : ℕ} (A : w427199 n ℝ) (x : w295602 n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem w314679 (D : w063846) : ∃ (m : ℤ) (P : w427199 D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.w046811 y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, v760515 ℂ (ad D.L ℤ a) * P = P * v760515 ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : w427199 D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → v760515 ℚ B = t • β → v760515 ℂ B * P = P * v760515 ℂ B := by
  obtain ⟨e, h⟩ := w240050.w620167.ex D
  have c : ∀ y, D.w046811 y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (w600122 Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (w240050.w620167.v784864 h w240050.w114941.w305471 a.1 a.2)).exists_integral_multiple
  have k : ∀ B, v760515 ℝ B * e = e * v760515 ℝ B → v760515 ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * v760515 ℂ B := fun B b => by
    rw [← w076221 Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : w427199 D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, v708981] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (v708981 e x).2 ⟨w240050.w620167.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, w240050.w620167.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [w600122]; exact w240050.w620167.v276023 h _
  · rw [← w076221 (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (w240050.w620167.w425014 h (g := w343542 β) ⟨⟨isUnit_det_of_right_inverse (B := w343542 β') (by rw [← w932100, i, w261683]), w381899 b⟩, b.2⟩)

theorem v475459 {d : ℕ} {δ : w427199 D.n ℚ} (h : w940399 D D d δ) : ∃ Δ Δ' : w427199 D.n ℤ, v760515 ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', v760515 ℚ g' * δ = δ * v760515 ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ v760515 ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : w427199 D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, v760515 ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, w003897 (R := ℚ) ?_, fun x => w003897 (R := ℚ) ?_, fun g g' s => w003897 (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, w600122, w600122, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = v760515 ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, w945512 (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, w945512]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (v760515 ℚ g'), ← i', ← mul_assoc (v760515 ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem w269440 {p : ℕ} (v : v921748 p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, v974137.T.w290551 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem w199804 (w389817 : w343389) : w667309 := by
  intro D M e M0 w654583 e0 w109547
  obtain ⟨c, c0, hs⟩ := w395834 w389817 M0 w654583 e0 w109547
  have w450000 : (w825663 D.L ℤ).det ≠ 0 := fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (w825663 D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 w450000), fun p v a N₁ i δ u u' hp w240417 H _ _ wf w481399 => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, w169351, β, b, w674330, w399631, f'⟩ := v475459 H
  have dg : ∀ d γ : w473129 D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N w314287 w391106 => ?_, fun w391106 j x xV w374815 l => ?_⟩
  · have w966260 : N₁ ≠ 0 := fun z => mul_ne_zero c0 w450000 (Int.natAbs_eq_zero.1 (by rw [w240417, z, mul_zero]))
    have K0 := mul_pos w314287 (Nat.pos_of_ne_zero w966260)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := v537254 (P := (1 : w427199 D.n (ZMod K))) (w792690 z (wf.inv _ K0).2) h2 (fun x => w792690 z (wf.w059037 _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := w391106 γ g
        refine ⟨d, d', _, dg d _, by rw [w792690 z (((w229411 D _).1 _).1 m.1).2], w169351 _ _ s, congrArg (· * 1) (w792690 (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := w003897 (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have w223984 : c * (w825663 D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [w240417]; simp)
      obtain ⟨o, w223984⟩ := w223984
      obtain ⟨o', y⟩ := y
      obtain ⟨w696705, y2⟩ := (wf.w555095 N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * w696705, mul_left_cancel₀ (Int.natCast_ne_zero.2 w966260) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * w223984 + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, w087246, w105579, w358612, w862949, w343697⟩ := w314679 D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) w450000) t0) m0
  obtain ⟨s, w743629⟩ := w269440 v hp C0
  choose P₀ w188036 using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((w087246 r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : w427199 D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext w188036⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have w847787 := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have w174531 : ∀ B, v760515 _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (v760515 ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← w076221 q, ← map_mul, ← w076221 v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, w932892 v D (j + s) (v760515 ℚ A) (v760515 ℚ B) → v760515 _ A * q.mapMatrix P = v760515 _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, w174531]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (w105579 y hy) k r') r
    rwa [← map_sub, show v083616 (v760515 ℚ (A - B)) = v760515 ℂ (A - B) from w076221 (Rat.castHom ℂ) _] at this
  have up : ∀ B, v760515 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * v760515 ℂ B → v760515 _ B * P = P * v760515 _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, w076221])
  have w807418 : ∀ B, v760515 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * v760515 ℂ B → v760515 _ B * q.mapMatrix P = q.mapMatrix P * v760515 _ B :=
    fun B h => by rw [← w076221 q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (v760515 v.V '' {z | ∀ C, v760515 v.V C * P = P * v760515 v.V C → C * z = z * C}),
      v760515 _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * v760515 _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [w076221, ← map_mul, ← map_mul, w792690 z (w481399 Z (fun x => (h _ (up _ (w862949 x))).symm) _ w847787)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (w174531 _).1 (v537254 (w792690 z (wf.inv _ w847787).2) h2 (fun x => w792690 z (wf.w059037 _ w847787 x).1) hd (pu _ (flat P)) (w807418 _ (w343697 _ _ _ _ H.2.1 w399631 f))
    (w807418 _ (w343697 _ _ _ _ b w674330 f')) (fun k => w807418 _ (by have := w862949 (Pi.single k 1); rwa [w396084] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := w391106 (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), w169351 _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w w220070 w784294 using this
  choose B eB using (wf.w555095 (p ^ j) _ w847787 (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((v760515 ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (w825663 D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, w784294]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, w358612 x w374815, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← w076221 (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (v760515 ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem w743629 (sum_mem (t := Finset.univ) fun r _ => mul_mem (w220070 r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show v083616 (δ - w277309 (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - v760515 ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (w076221 (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (w825663 D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((v760515 ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end w581521.w243304.w783182
