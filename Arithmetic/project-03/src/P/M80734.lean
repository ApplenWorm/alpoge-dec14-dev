import P.M39483
import P.M91717

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w357067 w357067.w664428 Matrix Module NumberField w439130.w611278 w814108

theorem w017300 : w439130.w611278.w960567.w279537 := by
  intro M hM w376869 g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨by unfold w439130.w611278.w960567.w800876; positivity, ?_⟩
  unfold w439130.w611278.w960567.w800876
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  let B : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : w236420 (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : w421579 Ω := s
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin A.dim) →+ w632472 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ w443008 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (w502884 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, w996971 Ω (Sum.elim l.1 l.2)⟩)
  have tr : w062698 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← w996971, ← hP] at q
    exact w118873.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (w118873.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := w069731 B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] w340002 := ⟨algebraMap L w340002, fun _ => rfl⟩
  have emb := w037338 s (even_iff_two_dvd.2 (.trans (by decide) w376869)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (w443008 Ω 0))
  choose y hy using fun c => w242173.K.w985020 1 (e.comp (algebraMap L w340002)).fieldRange
    (x := w855666 c * (w619250 M Ω (w443008 Ω 0) c / w619250 M Ω (w443008 Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := w488465 e hσ
      obtain ⟨ε, hε⟩ := w357067.K.w286251 e
      obtain ⟨phase, k⟩ := w358078 (hσ := hσ) tr principal hM.ne' w376869 (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := w376869
        rw [map_pow, hε, map_one, ← zpow_natCast, ← w368857,
          w561525.w001669 (t := 0) (16 * k ^ 2) (by push_cast; ring), w561525.w287139]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := w996960 (w491231 w123946.v490912) rfl N₀ o
        exact ((w409063.w462507 rfl _ _ (w509223 hσ) Q).trans (w409063.w462507 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (w350878 B e rfl (((w300491.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := w171972.w196243 K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : v419327 K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, v790910.w985020 fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * w217432.v163401 le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (w217432.v163401 le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot w340002 (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L w340002), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨w619250 M Ω (w443008 Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L w340002) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ w012098 => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.w176660 M 0) c
    simp only [w242173.K.v821038, w242173.K.v159054, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show w040329 (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      w360781 s.1]
    simpa [w561525.w287139] using Or.inl v
  let v : w807688.w793557 L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext w012098.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine w595874 (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => v297605.w250224 ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd


end w595962

