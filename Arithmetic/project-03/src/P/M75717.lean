module
public import P.M69832
public import P.M41209

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 Fintype

variable {g M : ℕ}

def w970432 (P : w466598 g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.v185394 k) :=
  P.v714870.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def w110054 (P : w466598 g M) (f : Frame g M) : Finset P.v185394 :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.v185394))ᶜ

structure w275843 (P : w466598 g M) where
  c : ℕ
  w444814 : 0 < c
  W : Frame g M → MvPolynomial P.v185394 ℤ
  w945878 : ∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g)
  w341850 : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f)
  D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ
  w723425 : ∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2)
  w686397 : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.v185394 ℤ
  w598866 : ∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g)
  w042816 : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
    aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n)
  w947816 : ∀ k, aeval P.w763552 (ch k) ≠ 0
  w341480 : ∀ σ, w908040 σ → (w890875 M σ).1 ≠ 0 → ∃ k,
    aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  w667821 : Fin m → Fin r × Frame g M × (Fin g → w935068 g M)
  eqn : ∀ α, w110054 P (w667821 α).2.1 → MvPolynomial P.v185394 ℤ
  Δ : Fin m → MvPolynomial P.v185394 ℤ
  w399424 : ∀ α i, eqn α i ∈ P.v714870
  w720922 : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.v668546 e
  w245440 : ∀ α, (Matrix.of fun i j : w110054 P (w667821 α).2.1 =>
    pderiv (j : P.v185394) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.v714870, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  w960721 : ∀ α, W (w667821 α).2.1 ∉ P.v714870 ∧ D (w667821 α).2.2 ∉ P.v714870 ∧
    C a * (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1) ∣ Δ α
  w039656 : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.v714870 ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : w594081 g => algebraMap P.v687809
      (Localization.Away (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f i)))) :
    MvPolynomial (w594081 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  w246749 : 0 < N₁
  w301045 : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  w018648 : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (w970432 P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ w970432 P k ω) ∧
      (∀ f, W f ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ w970432 P k ω) ∧
      (∀ E, D E ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ w970432 P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.v185394 k ⧸ w970432 P k ω)
        [Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure w275843.v686540 {P : w466598 g M} (d : w275843 P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : w786004 S (Sum.elim (fun l => w415910 g (P.w763552 l)) (w907575 M))
  weight : ∀ y, P.wt y ≤ S
  w849280 : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  w382262 : (∀ f, v992012 S (d.W f)) ∧ (∀ E, v992012 S (d.D E)) ∧ (∀ k, v992012 S (d.ch k)) ∧
    v992012 S (X (Sum.inr P.root) : MvPolynomial P.v185394 ℤ)
  w961102 : ∃ f : Fin S → MvPolynomial P.v185394 ℤ,
    (∀ j, f j ∈ P.v714870 ∧ v992012 S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.v668546 e) ∧
    (∀ F ∈ P.v714870, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧ w596923 S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.v185394 ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ v992012 S Δ ∧
      (Matrix.of fun i j : w110054 P (d.w667821 α).2.1 => pderiv (j : P.v185394) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

private theorem w504259 {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem w145568 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem w822774 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem w859108 {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem w962930 {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem w245433 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := w729997.w804999 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => w504259 _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem w563861 (P : w466598 g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    {Ψ : Type} (U : Ψ → P.v687809) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : w594081 g => algebraMap P.v687809 (Localization.Away (U l))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (fr l i)))) :
        MvPolynomial (w594081 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {w517287 : MvPolynomial P.v185394 ℤ} (w112793 : w517287 ∉ P.v714870)
    (ht : Ideal.Quotient.mk P.v714870 w517287 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))]
    (f : Frame g M) (hf : W f ∉ P.v714870) {w896646 : MvPolynomial P.v185394 ℤ} (w690464 : w896646 ∉ P.v714870)
    (hfu : (aeval fun i : w594081 g => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w896646))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f i)))) :
        MvPolynomial (w594081 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.v714870 w896646)).toRingHom.Etale) :
    Nonempty (v160468.w114334 ℤ
      (fun s => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f s)))))
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 (W f)))) := by
  classical
  have w596599 : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) := inferInstance
  let ι : P.v687809 →+* w951984 g := Ideal.Quotient.lift P.v714870 (aeval P.w763552).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.v714870 G) = aeval P.w763552 G := fun G => rfl
  have w337739 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have w713276 : ∀ G, G ∉ P.v714870 → aeval P.w763552 G ≠ 0 := fun G hG h => hG ((P.v583550 G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.v714870 w517287)) := (w713276 w517287 w112793).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.v714870 w517287) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g)
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.v714870 w517287)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [w337739 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : w594081 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((w200425 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
  have hd : ∀ a r, d a (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r) =
      w200425 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have w557112 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f' j)))))).det =
      algebraMap (w034115 g) (w951984 g) (w725268 M f') := by
    intro f'
    rw [show w725268 M f' = w637918 fun s => w252331 M (f' s) from rfl, ← w772568]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have w477261 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
          (Ideal.Quotient.mk P.v714870 (X (Sum.inl a))))) = ⊤ := by
    have h := w729997.w460115 (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 w517287) U ht
      (fun l i => Ideal.Quotient.mk P.v714870 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have w356173 : algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
      (Ideal.Quotient.mk P.v714870 w896646) ≠ 0 := fun h => w713276 w896646 w690464 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (w034115 g) (w951984 g) (w725268 M f) ≠ 0 := fun h =>
    w713276 _ hf (by rw [hW, h, mul_zero])
  refine w439130.w056416.w201937 hinj _
    (fun f' => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 (W f'))) d (c : w951984 g) (fun f' => ?_) w477261
    (fun ω hω => @w729997.w664481 ℤ _ (w951984 g) (w594081 g) _ _ _ _ _ _ _ _
      w596599 _ _ hinj _ _ w356173 (w245433 _ _ _ hfu) d
      (by have h := w557112 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, w557112]

private theorem w415001 (hM : 0 < M) :
    Polynomial.aeval (w794249 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : w794249 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [w794249, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem w275843.w976143 {P : w466598 g M} (d : w275843 P) {S : ℕ} (hd : d.v686540 S)
    (w926297 : w131898 g M) : ∃ T : w651927 g M, w284411 T S := by
  classical
  obtain ⟨-, hM, -, hfin, w592256, -, -, w062432, -⟩ := w926297
  have w713276 : ∀ G, G ∉ P.v714870 ↔ aeval P.w763552 G ≠ 0 := fun G => (P.v583550 G).not
  obtain ⟨value, w012739⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, w137641 τ →
      ∀ (G : MvPolynomial P.v185394 ℤ) (F : w034115 g), aeval P.w763552 G = algebraMap (w034115 g) (w951984 g) F →
        ∀ x : w144373 g, x.1 none = 1 → w144437 x.1 = τ →
          aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : w137641 τ then (P.v950857 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.v950857 hτ).choose_spec⟩
  have w681601 : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.w246749) d.w018648
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have w463522 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have w628794 : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have w350527 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.v714870 (d.W f))).radical := fun N hN k =>
    w822774 _ _ (w145568 (w463522 N hN) (d.w301045 k).1)
  have w218517 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (d.D E))).radical := fun N hN k =>
    w822774 _ _ (w145568 (w463522 N hN) (d.w301045 k).2)
  have w114889 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → w935068 g M) =>
        Ideal.Quotient.mk P.v714870 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.v714870 (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have w155199 : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [w155199, map_mul (Ideal.Quotient.mk P.v714870) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.v714870 (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.v714870 (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.v714870 (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (d.D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, w350527 N hN k⟩, w218517 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨w037897, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k))) :=
    fun N hN k => w729997.w289776 _ _ (w114889 N hN k) fun p =>
      w729997.w657367 _ (d.etale k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ∈ P.v714870 := by
    intro y
    obtain ⟨q, hq, w190203⟩ := P.integral y
    refine ⟨q, hq, (P.v583550 _).2 ?_⟩
    have hφ : (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) :=
      MvPolynomial.ringHom_ext (fun n => w504259 _ _ n)
        (fun a => by simp [w466598.w763552])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans w190203
  refine ⟨{
      cone :=
        { θ := w935068 g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.v714870,
          w582376 := fun G hG n => P.w216790 hG n, integral := hint,
          k₁ := w277345 g, W := d.W, w945878 := d.w945878,
          bound := fun α => w110054 P (d.w667821 α).2.1,
          eqn := d.eqn, w399424 := d.w399424, Δ := d.Δ, w720922 := d.w720922,
          w245440 := d.w245440, span := d.span }
      w693887 := Equiv.refl _, w322887 := Equiv.refl _, value := value, c := d.c, w444814 := d.w444814, k₁_eq := rfl,
      w207695 := ?_, ρ := (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom,
      w442869 := rfl, w527834 := fun a => aeval_X _ _, w426594 := d.w341850, D := d.D, w723425 := d.w723425,
      w091052 := d.w686397, root := X (Sum.inr P.root), w950674 := ?_,
      w898745 := (aeval_X _ _).trans P.w139191,
      r := d.r, ch := d.ch, w598866 := d.w598866, w042816 := ?_,
      w825449 := fun k => (w713276 _).2 (d.w947816 k),
      w442412 := fun F hF => P.w298428 hF, w841136 := ?_,
      w828218 := fun G d hG => P.w442569 hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, w578742 := w681601, smooth := hsmooth,
      w191880 := fun N hN k => w859108 _ (w350527 N hN k),
      w748187 := fun N hN k => w859108 _ (w218517 N hN k), w802952 := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, w497726 := Polynomial.cyclotomic.monic _ _,
      w892132 := ?_, w054517 := fun p hp w237598 => (d.fibre p hp fun h => w237598 (h.trans w628794)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, w860637 := ?_, w301045 := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.w849280.1, hd.w849280.2.1, hd.w849280.2.2.1, (Fintype.card_fin d.m).trans_le hd.w849280.2.2.2.1,
      hd.w849280.2.2.2.2⟩, hd.w382262, hd.w961102⟩
  · intro τ hτ
    obtain ⟨x₀, w705225, w662807⟩ := w959643 hτ 1
    have w573381 : ∀ (G : MvPolynomial P.v185394 ℤ) (F : w034115 g),
        aeval P.w763552 G = algebraMap (w034115 g) (w951984 g) F →
        aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = w439130.w056416.w999892.v080867 x₀ F :=
      fun G F h => w012739 τ hτ G F h x₀ w662807 w705225
    have w513829 : ∀ f, w439130.w056416.w999892.v080867 x₀ (w725268 M f) = w593078 M τ f := fun f => by
      change (w725268 M f).1 x₀ = _
      rw [w629404, w662807, w705225, one_pow, one_mul]
    have hT : ∀ σ, w439130.w056416.w999892.v080867 x₀ (w890875 M σ).1 = w941579 M τ σ := by
      intro σ
      rw [w890875, SubmonoidClass.coe_finsetProd, map_prod, w941579]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (w252331 M (σ s)).1 x₀ = _
      rw [w025360, w662807, w705225, one_mul]
    have w133151 : ∀ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (d.W f) =
        d.c * w593078 M τ f := fun f => by
      rw [w573381 (d.W f) ((d.c : w034115 g) * w725268 M f) (by rw [map_mul, map_natCast]; exact d.w341850 f),
        map_mul, map_natCast, w513829]
    have w675665 : ∀ E, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (d.D E) =
        d.c * w439130.w056416.w999892.v080867 x₀ (w829896 M E) := fun E => by
      rw [w573381 (d.D E) ((d.c : w034115 g) * w829896 M E) (by rw [map_mul, map_natCast]; exact d.w686397 E),
        map_mul, map_natCast]
    have hI : ∀ G ∈ P.v714870, aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = 0 := fun G hG =>
      (w573381 G 0 (by rw [map_zero]; exact (P.v583550 G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := w062432.2 τ hτ
    let φ : w666587 g M →+* ℂ :=
      (w439130.w056416.w999892.v080867 x₀).toRingHom.comp (w666587 g M).val.toRingHom
    have w483415 : φ (w890875 M σ) ≠ 0 := by
      change w439130.w056416.w999892.v080867 x₀ (w890875 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := w962930 φ _ (w062432.1 σ hσ).1 w483415
    obtain ⟨E, hE⟩ := w962930 φ _ (w062432.1 σ hσ).2 w483415
    change w439130.w056416.w999892.v080867 x₀ (w725268 M f) ≠ 0 at hf
    change w439130.w056416.w999892.v080867 x₀ (w829896 M E) ≠ 0 at hE
    rw [w513829] at hf
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.w444814.ne'
    change (∀ G ∈ P.v714870, aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (d.W f) = d.c * w593078 M τ f
    refine ⟨hI, ?_, ⟨f, by rw [w133151]; exact mul_ne_zero hc' hf⟩, w133151⟩
    obtain ⟨w875864, w293437⟩ := d.w341480 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra w264725
    push Not at w264725
    let ψ : MvPolynomial P.v185394 ℤ →+* ℂ :=
      (aeval (Sum.elim (w667951 M τ) fun y => value y τ) : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.v714870 ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact w264725 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.w039656 w875864 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (w667951 M τ) fun y => value y τ) (C d.a * (d.ch w875864 * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, w573381 _ _ w293437, hT, w675665, w133151] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.w847378]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.v185394)
  · intro k
    obtain ⟨n, hn, e⟩ := d.w042816 k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [w692956, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.w042816 k
    obtain ⟨hx, hxi⟩ := P.w299009 G
    obtain ⟨m', hm'⟩ := w805270 hfin w592256 w062432 hn hx hxi
    obtain ⟨F, hF, w826622⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.w763552 G * aeval P.w763552 (d.ch k) ^ m' = _
    rw [e, ← w826622]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.v714870 at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.v714870
    · have h0 : (0 : P.v687809) ∈ Submonoid.powers (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have w799918 : aeval P.w763552 (d.ch k) ≠ 0 := fun h =>
        ht ((P.v583550 _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.v714870 := by
        by_contra w264725
        push Not at w264725
        obtain ⟨n, hn⟩ := w218517 N hN k
        have w882262 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (w264725 E))
        rw [w882262, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.v583550, map_pow] at hn
        exact ht ((P.v583550 _).2 (pow_eq_zero_iff'.1 hn).1)
      have w690464 : C d.a * (d.ch k * d.D E * d.W f) ∉ P.v714870 := by
        rw [w713276, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero w799918 ((w713276 _).1 hE)) ((w713276 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (w951984 g) := charZero_of_injective_algebraMap (algebraMap ℚ (w951984 g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact w563861 P d.W d.w341850
        (fun p : Frame g M × (Fin g → w935068 g M) =>
          Ideal.Quotient.mk P.v714870 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (w114889 N hN k) f hf w690464 (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.v185394 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.v714870
    rw [P.v583550, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.w139191, Polynomial.aeval_algebraMap_apply, w415001 hM, map_zero]
  · intro p hp w237598 w219224 _ _ ω hω
    exact (d.fibre p hp fun h => w237598 (h.trans w628794)).2 w219224 ω hω
  · intro α
    exact ⟨(d.w667821 α).1, (d.w667821 α).2.1, (d.w667821 α).2.2, (d.w960721 α).1, (d.w960721 α).2.1,
      (dvd_mul_left _ _).trans (d.w960721 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.w039656 k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (w786004 S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (w415910 g) (aeval_X P.w763552 l)
    · rfl

end w439130.w611278.w808686
