import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w458308 {K : Type} [Field K] (s r u w093081 w684624 η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (w924030 : w093081 ≠ 0) (hcz : w684624 ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * w093081 ^ k * r) ^ m)⁻¹ * ((w093081 / w684624) ^ m * (η / w684624 ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (w684624 ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem w078596 : w092010 := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, w500833⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with w573381
  let O : X.Opens := ⟨t ∩ {z | w784698 z v} ∩ ⋂ i, {z | u * s i ∈ w461946 z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have w961853 : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [w573381] at w961853
  have hr0 : r j ≠ 0 := by rintro h; simp [w573381, h] at w961853
  have w924030 : c y ≠ 0 := by
    intro h; have := (ht y w500833).1; simp [h] at this
  refine ⟨O, j, ⟨⟨w500833, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [w573381, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, w525928⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have w458178 : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [w458308 (s i) (r j) u (c y) (c z) η m k hu0 hr0 w924030 hcz w458178]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem w525928.2.2 _

end w439130.w285463.v861911
