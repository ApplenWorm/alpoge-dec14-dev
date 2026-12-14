module
public import P.M36938
public import P.M39302
public import P.M65291

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 w439130.w611278 Fintype w808686
open scoped Nat

public theorem w698663 : w533257 := by
  classical
  intro w146159 w483684 w155938 G G' w633919 hT w977455 g M s T R U w926297 hs hR hU
  obtain ⟨N, F, ι, hN₀, w679712, w373821, hrank, w365541, hcard, w721131, ⟨hF⟩, w799002⟩ :=
    w977455 g M s T R U w926297 hs hR hU
  obtain ⟨hg2, -⟩ := w926297
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos w679712 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := w808686.w250293 w633919 hgs w679712 w373821 hrank w365541 hN₀
  obtain ⟨b, w860044⟩ : ∃ b, b = (F.rank + 1) * (F.w341637 + 2 + (g - 1)) := ⟨_, rfl⟩
  have w917417 : b ≤ (g + F.rank) * (F.w341637 + 2 + (g - 1)) := by
    rw [w860044]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (w808686.w962195 G s N F.w757149) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, w917417.trans hb.1, w155938 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.w950674, T.w497726, T.w892132, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : w808686.w962195 G s N F.w757149 < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have w740497 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.w578742 h
    have := (le_max_left T.N₀ N).trans ((le_max_right (w808686.w962195 G s N F.w757149) _).trans hp₁)
    omega
  have w237598 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (w808686.w962195 G s N F.w757149) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.w054517 p hpp w740497).map (f := algebraMap (ZMod p) (w357961.w080701.w702044 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (w357961.w080701.w702044 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, w925751, w381439, w916011, w506377⟩ := w808686.w135808 w633919.1 hT T hs hN hN₀ w679712 hF w721131
    hcard p hpp hp₀ (w357961.w080701.w702044 p) ω hω
  obtain ⟨𝒜, ⟨w144612⟩, hcov, hreg⟩ := w146159 T.cone.w708171 (w660187 g) (w209312 T R U).E T.cone.θ g hg F ι
    ((w209312 T R U).w223371 rfl (Ideal.Quotient.mk T.cone.I)) (w357961.w080701.w702044 p) ρ
    ⟨hF.w131944.symm T.k₁⟩ w799002
  have w423081 := T.fibre p hpp w740497 (w357961.w080701.w702044 p) ω hω
  have w624311 : ((N : ℕ) : w357961.w080701.w702044 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact w237598
  let w176318 : T.cone.w194004 (T.cone.w878996 T.root ω) 𝒜 :=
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
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.w945849.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (w357961.w080701.w702044 p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [w381439]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.w353766 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.w860637 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have w681542 : F.minor (hF.w461849.symm ∘ E) = T.cone.w353766 (T.D E) := by
          rw [hF.w414413]
          congr 2
          funext i
          simp
        refine hcov A x (hF.w131944.symm k') (hF.w461849.symm ∘ E) ?_ ?_
        · rw [w681542, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (w357961.w080701.w702044 p) ρ.Red)) (N : w357961.w080701.w702044 p) := by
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
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* w357961.w080701.w702044 p :=
          (x : (F.w355885 ρ).Red →+* w357961.w080701.w702044 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.w131944.symm k') ?_, hF.w945849.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact w624311
        · rw [show (F.w355885 ρ).jacobian = F.jacobian from rfl, hF.w295366, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have w155652 : (F.w355885 ρ).rank * (F.w355885 ρ).w044060 + ((F.w355885 ρ).rank + 1) * (F.w355885 ρ).w341637 =
      (b : ℤ) := by
    simp only [w558219.w355885, hF.w527088, hF.w546208, w860044]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := w483684 p (w357961.w080701.w702044 p) _ _ (F.w355885 ρ) 𝒜 _ b hp2 w144612 w155652
  refine ⟨F.w355885 ρ, 𝒜, w176318, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.w552726 = T.cone.k₁
  rw [hF.w153201, T.k₁_eq]

end w439130.w611278.w960669
