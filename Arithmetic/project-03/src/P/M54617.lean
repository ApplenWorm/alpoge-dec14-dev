module
public import P.M94049
public import P.M44348
public import P.M34674

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416 w439130.v587466 TensorProduct

variable {g M : ℕ}

theorem w432286 {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.w546409 {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w227598 (M : ℕ) (e : w935068 g M) (j : Fin g) :
    w912376 1 (w969531 g * w616038 {j} M e) :=
  ⟨fun τ => w970752 {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem w707411 : w912376 2 (w969531 g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem w613031.w838123 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) (a₀ : w935068 g M) {𝔪 : Ideal B} (w944744 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra w264725
  push Not at w264725
  refine w944744 (eq_top_iff.2 (T.w741979 a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact w264725 a

theorem w613031.w608036 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M)
    (T : w613031 g M c B) (a₀ : w935068 g M) {𝔪 : Ideal B} (w944744 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (w907575 (g := g) M)) →ₐ[B] B,
      s ⟨w907575 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.w838123 a₀ w944744
  obtain ⟨s, u, hs⟩ := T.w742584 hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem w613031.w780139 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M)
    (T : w613031 g M c B) (a₀ : w935068 g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : w667821 B (w907575 (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.w608036 hM a₀ (RingHom.ker_ne_top x)
  exact w439130.w611278.w780139 (w558969 M) x s a₀ hs
theorem w126505.w770609 {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : w126505 B ν g y)
    (P' : w126505 (w201531 B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (w667821 B y c)) (h : P'.v577474 c) : P.v577474 c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.w760620 (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace w651927

variable (T : w651927 g M)

structure w505523 (N : ℕ) (F : w558219 T.cone.w708171 (w660187 g) g) where
  w131944 : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.v796865 N (w131944 i)
  w461849 : F.w400530 ≃ w935068 g M
  w414413 : ∀ E, F.minor E = T.cone.w353766 (T.D (w461849 ∘ E))
  w945849 : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  w295366 : ∀ f, F.jacobian f = T.cone.w353766 (T.cone.W (w945849 f))
  w688782 : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.w353766 (X (.inl (w688782 f i)))
  w465943 : ∀ (d : ℕ) (G : w034115 g), w912376 d G → F.scale (w837711 g G) = 2 ^ d * w837711 g G
  w837574 : 0 < F.w757149
  w527088 : F.w719261 = 1
  w546208 : F.w463037 = 2
  w153201 : F.w552726 = w277345 g

theorem w083971 (j : Fin g) (r : T.cone.w708171) :
    w895158 j (algebraMap T.cone.w708171 (w660187 g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact w601364 j _

theorem w228704 (hS : v100749.w943614) (hM : 0 < M) (h2 : 2 ∣ M) (ht : w555918 g M) :
    ∃ (N : ℕ) (F : w558219 T.cone.w708171 (w660187 g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.w505523 N F) := by
  classical
  obtain ⟨N, hN, hN2, w387345⟩ := T.w323240 hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, w180603, w274796, w936621⟩ := w130503 g
  choose B w181264 w143851 using fun k => T.w993717 hN hN2 k
  have B' := fun k => (T.w952974 hN hN2 k).some
  choose P w513159 hPc w403388 w022361 using fun k => (B k).w917917 hM h2
  choose P' w949116 w189507 w070624 w855790 using fun k => (B' k).w917917 hM h2
  have w480449 := fun k => T.w895776 hM h2 ht hN hN2 k (P' k) (w949116 k)
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (w935068 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.w708171, ∃ (D : ℕ) (c : ℕ → T.cone.w708171),
      (∀ d, σ (algebraMap _ (w660187 g) (c d)) = 2 ^ d * algebraMap _ (w660187 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := w432286 T.cone.v668546 G
    refine ⟨D, fun d => T.cone.w353766 (weightedHomogeneousComponent T.cone.v668546 d G),
      fun d => T.w266816 w936621 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have w477261 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).w741979 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.w693887.symm a, (w143851 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', w307406, w424751, hrank, w573381, hlm, hsplit, hind⟩ :=
    w892743 (R := T.cone.w708171) (K := w660187 g) (ι := w935068 g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.v598205 σ hsum (w907575 M)
      (w558969 M) (w180603 M) c₀ (T.v796865 N) (T.v983474 hN)
      (fun a => T.cone.w353766 (X (.inl a)))
      (fun a => by
        have h := T.w266816 w936621 (isWeightedHomogeneous_X ℤ T.cone.v668546 (Sum.inl a))
        rwa [show T.cone.v668546 (Sum.inl a) = 1 from rfl, pow_one] at h)
      w477261 P P' (fun k j f => by rw [w949116, w513159]) (fun k => by rw [w189507, hPc]) (fun k => by rw [w070624, w403388])
      (fun k => (w480449 k).2 c₀) w387345 (fun k => (w480449 k).1) (fun k => (B k).w155231)
      (fun k => (B' k).w155231)
      (fun k _ w944744 => (B' k).w608036 hM c₀ w944744.ne_top)
  let F : w558219 T.cone.w708171 (w660187 g) g :=
    { w069212 := w935068 g M
      w400530 := w935068 g M
      Open := Fin T.r
      w042895 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := w594081 g
      injective := T.v598205
      scale := σ
      exists_sum := hsum
      coord := w907575 M
      w867504 := w558969 M
      w262637 := w180603 M
      origin := c₀
      den := T.v796865 N
      den_ne_zero := T.v983474 hN
      w034165 := fun k => ⟨4 ^ g, T.w266816 w936621 (by
        simpa using (isWeightedHomogeneous_C T.cone.v668546 (N : ℤ)).mul (T.w598866 k))⟩
      deriv := fun j => Derivation.w546409 (w895158 j) (T.w083971 j)
      w526046 := w024281 M
      volume := w375369 g T.c
      minor := fun E => T.cone.w353766 (T.D E)
      w719261 := 1
      w463037 := 2
      w804455 := w274796
      w186220 := fun e j => w936621 1 _ (w227598 M e j)
      w179812 := by
        rw [w375369, map_mul, map_natCast, w936621 2 _ w707411]
        ring
      w382116 := P
      w880853 := w513159
      w692627 := hPc
      w488174 := w403388
      w532347 := fun k E => by rw [w022361]; exact w181264 k E
      smooth := w387345
      faithful := fun k a => w126505.w770609 Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [w949116, w513159]) a (w387345 k a) ((w480449 k).2 a)
      w582376 := fun k => (B k).w155231
      order := n
      w018069 := w307406
      rank := rk
      projective := w424751
      finrank_eq := hrank
      w011551 := v
      w341637 := d
      w120579 := w573381
      form := l
      w581860 := hlm
      w232816 := hsplit
      w757149 := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).w780139 hM c₀ x
      frame := fun f i => T.cone.w353766 (X (.inl (T.w693887.symm (T.w322887 f.1 i))))
      jacobian := fun f => T.cone.w353766 (T.cone.W f.1)
      w552726 := w277345 g
      w674581 := fun f i => by
        have h := T.w266816 w936621 (isWeightedHomogeneous_X ℤ T.cone.v668546 (Sum.inl (T.w693887.symm (T.w322887 f.1 i))))
        rwa [show T.cone.v668546 (Sum.inl (T.w693887.symm (T.w322887 f.1 i))) = 1 from rfl, pow_one] at h
      w599597 := fun f => by
        have h := T.w266816 w936621 (T.cone.w945878 f.1)
        rwa [T.k₁_eq] at h
      w778950 := fun k => T.w678195 hN hN₀ k
      w802952 := fun k f => Classical.choice (T.w803696 hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    w131944 := Equiv.refl _
    den_eq := fun _ => rfl
    w461849 := Equiv.refl _
    w414413 := fun _ => rfl
    w945849 := Equiv.refl _
    w295366 := fun _ => rfl
    w688782 := fun f i => T.w693887.symm (T.w322887 f.1 i)
    frame_eq := fun _ _ => rfl
    w465943 := w936621
    w837574 := hN'
    w527088 := rfl
    w546208 := rfl
    w153201 := rfl }⟩⟩

end w651927

end w439130.w611278
