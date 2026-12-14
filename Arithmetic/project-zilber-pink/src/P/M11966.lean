import P.M00159
import P.M23460

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {y : w295602 D.n ℝ}

theorem w775083 (k : w738794) (h : w775528 D l r τ B q) (hy : y ∈ w409063 D (w093127 l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.w750543 𝒥 ∧ ∀ x ∈ w409063 D (w093127 l), ‖𝒥 x‖ ^ 2 * v376252 D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := w441061 h k (w199037 (τ y))
  have w450000 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(v376252 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.w825404 (w595371 D y) x ^ p,
    w964983.P.w065635 ((v568754.w499379 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((v568754.w499379 D).pow_mem f1 b)) (w410702 _) w450000 p, fun x hx => ?_⟩
  obtain ⟨ρ, w873201, -, n1, w570428⟩ := w079544 h hx hy
  have w253539 := (v458770 h hy).2.det_pos
  have w586492 := v424036 hy.1
  have w456038 := norm_pos_iff.2 (w450000 x hx.1)
  replace w570428 := congrArg (· ^ b) w570428
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast w873201.le, e, Real.rpow_natCast] at n1 w570428
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.w825404 (w595371 D y) x‖ ^ 2) ^ p * w570428 - (‖(τ x - w199037 (τ y)).det‖ ^ 2) ^ b * n1
theorem w717334 (sp : w194740) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (w163463 '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (w163463 u)ᵀ * Q = -(Q * w163463 u)) : w932335 v888293.toSubring (I • v708981 A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (w163463 '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((w223069 sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show w163463 ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem w671916 (k : w738794) (sp : w194740) : w399838.B.w510500 := fun D g r τ B q y u h ⟨hy, u1, w780697⟩ => by
  have fx : ∀ v : w295602 D.n ℝ, w093127 1 *ᵥ v = v := fun v => by rw [show w093127 1 = 1 from w261683, one_mulVec]
  replace hy : y ∈ w409063 D (w093127 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := w775083 k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, w499379 h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 w915672 x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := w964983.P.v761929 (D := D)
  obtain ⟨C', P⟩ := w839649 h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have w314287 : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA w314287
  have z : ∀ k, w283547 (A k) = (N : ℝ) • w729349 (u k) := fun k => funext fun i => by
    simpa [w283547, w729349, w684624] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have w617143 : ∀ k l, ad D.L ℝ (w283547 (A k)) *ᵥ w283547 (A l) = 0 := fun k l => by
    rw [z, z, w758509, smul_mulVec, mulVec_smul, w412362, u1]; ext; simp [w729349]
  have w020316 : y ∈ Submodule.span ℝ (w283547 '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ w314287).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) w780697
  have w209388 : ∀ k, ad D.L ℝ y *ᵥ w283547 (A k) = 0 := fun k => by
    rw [w605519, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (w283547 (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact w617143 k l) w020316)
  obtain ⟨m', V, R, w084346, -⟩ := w084346 h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => w770535 D y (w283547 (A k))).bddAbove
  obtain ⟨U', w247127, w187560⟩ := w252059 h w084346 hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨w020316, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, w209388 k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (w617143 k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨w630743, -, w367541, -⟩ := (w550940 g).1 _ (v458770 h hy)
  refine v048702 h hB P hy ?_ (w717334 sp w367541 (by rw [pow_three, w630743, mul_neg_one]) w247127 fun A a => ⟨(w187560 A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, w915672⟩ hx
  · rw [v926915, w108612]
    refine w717334 sp (U := ad D.L ℤ '' Set.range A) (w396750 (w915505 hy.1)) (w915505 hy.1).1
      (Submodule.mem_comap (f := w447472 D.L ℝ).1 (Submodule.span_le.2 ?_ w020316)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (w158903 a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact w776408 (by rw [w798397, w798397, ← w158903, ← w158903, ← sub_eq_zero, ← w343292, w617143, w611040])
    · have := w343292 (L := D.L) y (w283547 (A k))
      rw [w209388, w611040] at this
      rw [← w158903, w581521.L.w814766, w178655]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (w825663 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        w003932 (L := D.L) (w283547 (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (w187560 A a).1
    rw [w810138.w814766]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * w040329 (τ y) - J (Fin g) ℝ * (w187560 A a).2.1

end w581521.w926680.R
