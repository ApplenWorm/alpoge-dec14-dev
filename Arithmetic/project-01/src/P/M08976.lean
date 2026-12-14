module
public import P.M54836
public import P.M34499

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416 w439130.v587466 TensorProduct

variable {g M : ℕ}

namespace w651927

variable (T : w651927 g M)

theorem w321009 (hA : w011440) (hS : v100749.w943614) (hg : 0 < g) (hM : 0 < M)
    (h2 : 2 ∣ M) (ht : w555918 g M) :
    ∃ b : ℕ, T.cone.w010200 g (g * w277345 g - 2) b := by
  obtain ⟨N, F, hN, hN₀, ⟨hF⟩⟩ := T.w228704 hS hM h2 ht
  obtain ⟨p₀, w418967⟩ := T.w826864 hN hN₀ hF
  refine ⟨(g + F.rank) * (F.w341637 + 2 + (g - 1)), T.root, T.Φ, max p₀ (max T.N₀ N),
    T.w950674, T.w497726, T.w892132, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have w740497 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.w578742 h
    have := le_max_left T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  have w237598 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.w054517 p hpp w740497).map (f := algebraMap (ZMod p) (w357961.w080701.w702044 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (w357961.w080701.w702044 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, w925751, w381439, w916011, w506377⟩ := w418967 p hpp hp₀ (w357961.w080701.w702044 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ := hA T.cone.w708171 (w660187 g) g hg F _ ρ ⟨hF.w131944.symm T.k₁⟩
  have w423081 := T.fibre p hpp w740497 (w357961.w080701.w702044 p) ω hω
  have w624311 : ((N : ℕ) : w357961.w080701.w702044 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact w237598
  refine ⟨F.w355885 ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
    { toBase := Ideal.Quotient.mk T.cone.I
      w076330 := π
      w163762 := Ideal.Quotient.mk_surjective
      w411791 := w925751
      w990139 := Ideal.mk_ker
      w330403 := w381439
      w711992 := w916011
      w261796 := w506377
      index := hF.w945849.toEmbedding.trans (Function.Embedding.subtype _)
      w688782 := hF.w688782
      frame_eq := hF.frame_eq
      w295366 := hF.w295366
      w376142 := by
        intro φ hφ
        have hW : T.cone.W φ ∈ T.cone.I := by
          by_contra h
          exact hφ ⟨_, congrArg Subtype.val (hF.w945849.apply_symm_apply ⟨φ, h⟩)⟩
        have : map (Int.castRingHom (w357961.w080701.w702044 p)) (T.cone.W φ) ∈ RingHom.ker π := by
          rw [w381439]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.w353766 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.w860637 α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have w681542 : F.minor (hF.w461849.symm ∘ E) = T.cone.w353766 (T.D E) := by
          rw [hF.w414413]
          congr 2
          funext i
          simp
        refine hcov A x (hF.w131944.symm k') (hF.w461849.symm ∘ E) ?_ ?_
        · rw [w681542, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (φ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd φ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : φ (C (N : ℤ)) = (x.comp (algebraMap (w357961.w080701.w702044 p) ρ.Red)) (N : w357961.w080701.w702044 p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit w624311).map _
        · rw [w681542, w916011]
          intro h
          exact w423081.2.2.2.1 E hE (by rw [← w381439]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.w860637 α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* w357961.w080701.w702044 p :=
          (x : (F.w355885 ρ).Red →+* w357961.w080701.w702044 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : φ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.w131944.symm k') ?_, hF.w945849.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change φ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd φ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact w624311
        · rw [show (F.w355885 ρ).jacobian = F.jacobian from rfl, hF.w295366, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd φ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ w277345 g := by unfold w277345; omega
    have hgd : 2 ≤ g * w277345 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [v160468.w192698.v668546, w558219.w355885, hF.w527088, hF.w546208,
      hF.w153201]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end w651927

theorem w014568 (hC : w931620) (hF : w577392) (hA : w011440)
    (hS : v100749.w943614) : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.v907411 g M ∧ 𝒞.w010200 g (g * w277345 g - 2) b := by
  intro g hg
  obtain ⟨M₁, hM₁⟩ := hC g hg
  obtain ⟨M₂, hM₂⟩ := hF g
  refine ⟨4 * (M₁ + M₂ + 1), by positivity, fun M hM hdvd => ?_⟩
  have hle : 4 * (M₁ + M₂ + 1) ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  obtain ⟨T⟩ := hM₁ M hM (by omega) h4
  have ht := (hM₂ M hM (by omega) h4).2.1
  obtain ⟨b, hb⟩ := T.w321009 hA hS (by omega) hM (dvd_trans (by norm_num) h4) ht
  exact ⟨T.cone, b, T.v432604, hb⟩

end w439130.w611278
