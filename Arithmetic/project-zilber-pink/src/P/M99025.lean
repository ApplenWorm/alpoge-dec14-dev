import P.M07073

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R w581521.w608183 Polynomial
open Algebra (adjoin)
open w926680 (w871141)
open w209888.w543396 (v505362)
variable {D : w063846} {x : w295602 D.n ℝ} {η : w427199 D.n ℚ} {V : w508236 D.n}

theorem w493908 {n : ℕ} (N : ℕ) (A : w427199 n ℚ) : w871141 ((N : ℚ) • A) = (N : ℂ) • w871141 A := Matrix.ext fun _ _ => by simp [w871141]
theorem w282760 (hx : x ∈ D.X) (h : w954675 D.L η) (c : Commute (w343542 η) (ad D.L ℝ x)) (u : η.det ≠ 0) : v593690 (w871141 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : v593690 (w871141 η) ∧ ∀ μ ∈ spectrum ℂ (w871141 η), ‖μ‖ = 1 := w209888.w543396.w078532 η ▸ v939934 (w396750 (w915505 hx)) (by
    have := congrArg w343542 (h.w825663 (mul_nonsing_inv η u.isUnit))
    rw [w932100, w932100, show w343542 (w825663 D.L ℚ) = w825663 D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [w814766, mul_neg, neg_mul, mul_assoc, mul_assoc, w178655, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((w940439 (w493908 N η ▸ d.v376620 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, w579066, p, χ, q⟩ := w959523 ((Commute.refl (w871141 η)).smul_left (N : ℂ)) (w493908 N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ w579066 p, norm_mul, s χ (w309092.2 ⟨w, w579066, q⟩), mul_one, Complex.norm_natCast]

theorem w319400 (w525304 : w813492) : w739779 := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, w694113, w033666⟩ := w525304 D
  choose y w253539 hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((w033666 _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := v505362.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := w282760 hx h k u
  obtain ⟨f, f1, f2, w207706, w816711, w337210⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := w566004 f1 f2 w816711 w337210
  refine ⟨(w940439 dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => w253539 p))
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine v660036 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, w871141 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [w690420 (show Commute (w871141 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (w871141 η))
            (LinearMap.mulRight ℂ (w871141 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg w871141 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (w694113.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((w033666 _ r').2 ε r k).symm ▸ zero_mem _) (w694113.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := w732004 ((N' : ℂ) • w871141 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine v858588 (fun i j => ?_) (w384421 (dg.v376620 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 w816711 (by
    rw [← w493908]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ w207706).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact w265827 ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • w871141 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [w692049.w277309, map_apply, Matrix.smul_apply, smul_eq_mul, w871141] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := w174531 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end w581521.w248003.w971503
