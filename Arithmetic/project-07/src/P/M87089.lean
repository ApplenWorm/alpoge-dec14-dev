module
public import P.M01398
public import P.M25666
public import P.M27308
public import P.M40911
public import P.M20448
public import P.M33985
public import P.M41701
public import P.M07332

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev w193734 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem w640495 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply w573381
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance w193734.w121146 (p : ℕ) :
    MulAction SL(2, ℤ) (w193734 p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, w640495 g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def w816753 (p : ℕ) (a : w193734 p) (τ : ℍ) : ℂ :=
  (w258430 a.2 p : ℂ) * w709496 a.2 p a.1.1 τ

private theorem w259868 (p : ℕ) (g : SL(2, ℤ)) (a : w193734 p) (τ : ℍ) :
    w816753 p (g • a) τ =
      (w258430 a.2 p : ℂ) * w709496 a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem w935909.w231526 {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ w012249 p) (hf : w935909 p A f φ) (B : ℕ) :
    ∃ β : ℕ → w012249 p, w935909 p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem w891992 (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem w076961.w969518 (w350212 : w039463) (w931672 : w066765) (w769049 : w341627)
    (w720662 : w032589) (w143018 : w786731) (w513829 : w871048) (w065034 : w207341)
    (hF : w513139) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ w012249 p, x ∈ ι.fieldRange) (τ : ℍ) (hj : w949631 τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → w709496 k p v τ ∈ ι.fieldRange) (hL : w076961 t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, w425551, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.w940981
  have w354342 : ∀ a : T ⊕ w193734 p, ∃ β' : ℕ → w012249 p,
      w935909 p (A + p) (Sum.elim f (w816753 p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact w935909.w231526 (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, w063781⟩ := w720662 w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact w935909.w231526 hφ w063781 A
  choose β' hβ' using w354342
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (w816753 p) (g • a) (g • τ') =
      Sum.elim f (w816753 p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change w816753 p (g • w) (g • τ') = w816753 p w τ'
      rw [w259868, w769049]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ w193734 p => Sum.elim f (w816753 p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have w357609 : ∀ a, Sum.elim f (w816753 p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (w816753 p) a τ) := by
    intro a
    obtain ⟨P, w022361, hPc, hPe⟩ := w518567 w350212 (Sum.elim f (w816753 p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact w891992 _ w022361 hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have w639603 : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact w357609 (Sum.inl (c i))
  refine w202020 ι.fieldRange K.toSubfield hFE halg (b i τ) w639603 fun s hs => ?_
  obtain ⟨g, hg⟩ := w234589 w350212 w931672 (Sum.elim f (w816753 p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ w357609 (hFE hj)
    (hs _ hj).symm
  have w871227 : ∀ (k : Fin 3) v, v ≠ 0 →
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = w709496 k p v τ := by
    intro k v w573381
    have hmem : (w258430 k p : ℂ) *
        w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (w640495 g w573381))
    have h3 : (w258430 k p : ℂ) * w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (w258430 k p : ℂ) * w709496 k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, w573381⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', w591162, w278049⟩ := w488594 w769049 w143018 w513829 w065034 hF hp τ g w871227
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, w278049]
      _ = b i τ := hL.level γ' i w591162 τ
  have he : (⟨b i τ, w639603⟩ : K.toSubfield) =
      ⟨Sum.elim f (w816753 p) (g • Sum.inl (c i)) τ, w357609 _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end w387988
