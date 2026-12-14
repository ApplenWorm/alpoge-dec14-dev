import P.M47577
import P.M09199
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.X
open Matrix w581521.L w581521.w397618 w581521.v169275 NumberField
open w933418 (w940399 Eqv w277309 v083616)
open v977017 (v522024 w501362)
variable {r m : ℕ} (K : w559729) [FiniteDimensional ℚ K]

theorem v163401 (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ v522024 ℂ r → y ∈ v522024 ℂ r → c x = c y →
    (x - y) / m ∈ v522024 ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ v522024 ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ v522024 ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ v522024 ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem v343061 : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => w810138.w557246.w329596 w810138.F.w094303 K.toSubfield (w810138.w557246.w089290 _ fun _ => w810138.w557246.w351632 K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (w723876 : w057177) (w302158 : w097864) (w072722 : w909851) : w745613 := by
  intro D c 𝔱 U D₁ w141602 φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := w664520 f w723876 w302158 p q
  choose! g g1 g2 w731638 w969539 using h
  obtain ⟨F, _, cl, hc⟩ := v163401 K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := v343061 K
  obtain ⟨-, -, e, -, he⟩ := w072722 D c 𝔱 f.one.2.1
  have i := fun α a => (w001082 (g1 α a)).2.1
  have st := w031610 (W := v015092 U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have w408590 := w031610 (W := v015092 U) fun v a x b => Submodule.subset_span ⟨_, (w605519 x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have w656176 := fun ι α a => w393795 (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := w370625 f ▸ m
    exact w370625 f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (v481252 (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | w851664 D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => w617935 (L := D.L) (W := w581521.v015092 U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (w001082 (g1 α a)).2.2.1 (w656176 ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ w581521.v015092 U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := w370625 f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (w001082 m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := w370625 f ▸ w033576 m st y (w408590 y k)
    rw [← sub_eq_zero, ← b, w128633 D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.w384715.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ w581521.v015092 U := w370625 f ▸ ⟨x, rfl⟩
    have := (w001082 m).1.w059037 y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((w605519 y _).symm ▸ neg_mem (w408590 y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← w550753, ← b, mulVec_mulVec,
      mulVecLin_apply, ← v056009 f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, w851664 D₁ r 3 s → w851664 D₁ r 3 t → cs s = cs t → ∃ α : w427199 D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ v977017.w421579 D.L ℂ (D.w481399 U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (w001082 (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (w731638 s a).1 (w731638 t b).2 x y) fun ι => v676901
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (w001082 (w656176 ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (w731638 α a).1 x y)
    refine ⟨α, hα, ⟨(w001082 m).1, fun x n => w344716 m _ (Submodule.subset_span ⟨x, n, w572096 x⟩), _, ?_, w763445 (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (w969539 t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((w969539 s a).1 x y) ((w969539 t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := w431951 m st _ (Submodule.subset_span ⟨x, n, w572096 x⟩)
      rw [← hα, v481252] at this
      convert w101330.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := w234091.w634216.w883293 _ (hα ▸ (w001082 m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => w240050.w620167.v959090 (w501362 (Rat.castHom ℝ) hm) ((w932100 α β).symm.trans ((congrArg w343542 o).trans w261683))
      (f.w384715.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.w384715.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : v337716 (w343542 α *ᵥ z) = v337716 z := (w801708 _ _).trans ((congrArg (· *ᵥ v337716 z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (w033576 (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := w370625 f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.w384715.1.w481399.1
        simp only [Matrix.map_mul, w343542, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [w605519, mulVec_mulVec, w108612, this, zero_mulVec, neg_zero]; rfl)))
    change w343542 α *ᵥ (_ *ᵥ w343542 t *ᵥ _ + z) = _ *ᵥ w343542 s *ᵥ _ + z
    rw [mulVec_add, show w343542 α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← w932100, ← w932100, ← w932100, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | w851664 D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | w851664 D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, w560602, w531508⟩ := key _ _ a b u.symm
  obtain ⟨β, w747348, w583709, -, -, w623347⟩ := key _ _ b a u
  have w136914 : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, w747348, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have w037855 := mul_eq_one_comm.1 w136914
  obtain ⟨-, c2, w915672⟩ := v977017.w224645 M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, w915672, w905775⟩, -, -, w485701⟩ := (w915672.and (v977017.w224645 M0 (w747348 ▸ w583709)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, w531508 _ w136914, β, w623347 _ w037855, w037855, w136914, fun x y => ⟨w905775 x y, w485701 y x⟩⟩, j, A, w915672⟩, w560602, c2⟩, a3⟩

end w581521.w243304.X
