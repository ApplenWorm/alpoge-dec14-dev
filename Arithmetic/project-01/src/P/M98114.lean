import P.M86707

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w085608 : w042989 := by
  intro A _ B ρ w419095 w613781 is h x
  have nn : ∀ y, 0 ≤ B y y := fun y => by
    obtain rfl | h := eq_or_ne y 0
    exacts [by simp, (w613781 y h).le]
  suffices H : ∀ n : ℕ, ∀ x y, ρ x - x = 4 • y → B y y < n → y = 0 by
    obtain ⟨y, hy⟩ := h x
    rw [H ((B y y).toNat + 1) x y hy (by omega), smul_zero, sub_eq_zero] at hy
    exact hy
  intro n
  induction n with
  | zero => exact fun _ y _ h => absurd (nn y) (by omega)
  | succ n ih =>
    intro x y hy hn
    by_contra w253539
    obtain ⟨z, hz⟩ := h y
    have a := w613781 y w253539
    have b := nn (y + 2 • z)
    have c := is y y
    have d := is x y
    have e := nn (y + 4 • z + z)
    have f := w419095 y z
    have g := nn z
    have k := nn (2 • y + z)
    have l := nn (y + z)
    rw [sub_eq_iff_eq_add'.1 hz] at c d
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at b c
    obtain rfl := ih y z hz (by push_cast at *; omega)
    rw [sub_eq_iff_eq_add'.1 hy] at d
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, map_zero] at d
    push_cast at d
    omega

omit [DecidableEq ι] in
theorem w006831 (E : Matrix ι ι ℤ) (y : ι → ℝ) (s : ℂ) (θ : (ι → ℝ) → ℂ) : w062698 E y (s • θ) = s • w062698 E y θ := by
  ext p
  simp only [w062698, Pi.smul_apply, smul_eq_mul]
  ring

theorem v597811 : w109557 := by
  refine fun ι _ _ E J θ s s0 => ⟨fun T => ⟨T.w455305, ⟨T.w499379.cont.const_smul s, fun q w => ?_⟩, fun a => ?_,
    fun x => congrArg (s * ·) (T.even x), smul_ne_zero s0 T.ne⟩, fun g ⟨t, t1, h⟩ => ⟨t, t1, fun x y z w => ?_⟩,
    fun k Q G σ hσ N w314287 => ?_⟩
  · simpa only [w006831, Pi.smul_apply, smul_eq_mul, mul_assoc] using (T.w499379.w536605 q w).const_mul s
  · rw [w006831]
    exact (T.w443008 a).imp (by rw [·]) (by rw [·, smul_neg])
  · have := congrArg (s ^ 4 * ·) (h x y z w)
    simp only [Finset.mul_sum] at this
    simp only [w006831, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun c _ => by ring))
  · obtain ⟨u, ⟨⟨κ, e, h⟩, h'⟩, q⟩ := G σ hσ N w314287
    refine ⟨u, ⟨⟨σ s * κ / s, e, fun a => ?_⟩, h'⟩, q⟩
    simp only [w006831, Pi.smul_apply, smul_eq_mul, map_mul, h]
    field_simp

theorem w326862 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : ι → ι → R) (y : Matrix ι ι S) :
    ((of fun j i => f i j).map φ * y).trace = ∑ i, ∑ j, y i j * φ (f i j) := by
  simp only [Matrix.trace, diag_apply, mul_apply, map_apply, of_apply, mul_comm]
  exact Finset.sum_comm

theorem w004690 {V : Type} [AddCommGroup V] [Module ℚ V] (p : Matrix ι ι ℚ →ₗ[ℚ] V) (y : Matrix ι ι ℚ) :
    p y = ∑ i, ∑ j, y i j • p (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single y]
  simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem w912168 (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ w000152 (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ w065835 (U : Set (Matrix ι ι ℚ)), (w343542 B * Y).trace = 0 := by
  refine ⟨fun h B hB => (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℝ ℝ ∘ₗ
    LinearMap.mulLeft ℝ (w343542 B)))).2 ?_ h, fun h => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change (w343542 B * w343542 y).trace = 0
    rw [← w932100, w523011, hB y hy, Rat.cast_zero]
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := U))
  have e : Y = ∑ i, ∑ j, Y i j • w343542 (p (single i j 1)) := by
    ext a b
    have := h (of fun j i => (LinearMap.id - U.subtype ∘ₗ p : _ →ₗ[ℚ] Matrix ι ι ℚ) (single i j 1) a b) fun y hy => by
      have := Matrix.ext_iff.2 (w004690 (LinearMap.id - U.subtype ∘ₗ p) y) a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
      refine (w326862 (RingHom.id ℚ) _ y).trans (this.symm.trans ?_)
      simp [show p y = ⟨y, hy⟩ from LinearMap.congr_fun hp ⟨y, hy⟩]
    replace := (w326862 (Rat.castHom ℝ) _ Y).symm.trans this
    simpa [Matrix.sum_apply, w343542, mul_sub, single, ite_and, sub_eq_zero, apply_ite (Rat.cast : ℚ → ℝ)] using this
  exact e ▸ Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (p _).2, rfl⟩)

theorem w777873 (U : Submodule ℚ (Matrix ι ι ℚ)) : w065835 (w065835 (U : Set (Matrix ι ι ℚ))) = U := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx y hy => (trace_mul_comm _ _).trans (hy x hx)
  by_contra h
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have e : ∀ y, ((of fun j i => f (single i j 1)) * y).trace = f y := fun y =>
    (w326862 (RingHom.id ℚ) _ y).trans (w004690 f y).symm
  exact f1 ((e x).symm.trans ((trace_mul_comm _ _).trans (hx _ fun y hy =>
    (e y).trans (f2.le (Submodule.mem_map_of_mem hy)))))

theorem v385814 : w588463 := fun _ _ _ U => ⟨w777873 U, fun x => ⟨fun h => (w777873 U).le fun B hB => by
  have := (w912168 U _).1 h B hB
  rw [← w932100, w523011, trace_mul_comm] at this
  exact_mod_cast this, fun h => Submodule.subset_span ⟨x, h, rfl⟩⟩, w912168 U⟩

theorem w450000 : v436134 := by
  refine fun ι _ _ => ⟨fun T => ?_, fun U A h => (w777873 U).le fun y hy => ?_⟩
  · let φ : Matrix ι ι ℚ →ₗ[ℚ] T → ℚ := LinearMap.pi fun B => traceLinearMap ι ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (w277309 B.1)
    obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    obtain ⟨ψ, hψ⟩ := s.exists_extend
    have e1 : ∀ x, φ (ψ (φ x)) = φ x := fun x => by
      rw [show ψ (φ x) = s (φ.rangeRestrict x) from LinearMap.congr_fun hψ (φ.rangeRestrict x)]
      exact congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
    choose e z e0 hz using fun B : T => w542386 (ψ (Pi.single B 1))
    refine ⟨∏ B, e B, Finset.prod_pos fun B _ => e0 B, fun N A h => ?_⟩
    choose m hm using fun B : T => (mul_dvd_mul_right (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem e (Finset.mem_univ B))) N).trans (h B B.2)
    have e2 : w277309 (N • ∑ B, m B • z B) = ψ (φ (w277309 A)) := by
      rw [w693582, show w277309 (∑ B, m B • z B) = ∑ B, w277309 (m B • z B) from map_sum w129769 _ _, Finset.smul_sum,
        LinearMap.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [w693582, ← hz, smul_smul, smul_smul, show φ (w277309 A) B = (w277309 B.1 * w277309 A).trace from rfl, ← w418333, w887630, hm]
      congr 1
      · push_cast
        ring
      · congr 1
        ext C
        simp [Pi.single_apply, eq_comm]
    refine ⟨A - N • ∑ B, m B • z B, fun B hB => ?_, fun i j => by rw [sub_sub_cancel]; exact Dvd.intro _ rfl⟩
    have : (w277309 B * ψ (φ (w277309 A))).trace = (w277309 B * w277309 A).trace := congrFun (e1 (w277309 A)) ⟨B, hB⟩
    rw [← e2, ← w418333, ← w418333, w887630, w887630] at this
    rw [mul_sub, trace_sub, Int.cast_injective this, sub_self]
  · obtain ⟨e, z, e0, hz⟩ := w542386 y
    obtain ⟨B, hB, c⟩ := h ((z * A).trace.natAbs + 1) (by omega)
    have w277002 : (z * B).trace = 0 := by
      have := hy _ hB
      exact_mod_cast (show ((z * B).trace : ℚ) = 0 by rw [← w887630, w418333, ← hz, Matrix.smul_mul, trace_smul, this, smul_zero])
    have : (((z * A).trace.natAbs + 1 : ℕ) : ℤ) ∣ (z * (A - B)).trace :=
      Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => (c j i).mul_left _
    rw [mul_sub, trace_sub, w277002, sub_zero] at this
    have a0 : (w277309 (z * A)).trace = 0 := by
      rw [w887630, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega), Int.cast_zero]
    rw [w418333, ← hz, Matrix.smul_mul, trace_smul, trace_mul_comm] at a0
    exact (smul_eq_zero.1 a0).resolve_left (by positivity)

end w230523
