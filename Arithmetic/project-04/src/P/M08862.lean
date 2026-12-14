import P.M06414
import P.M28292
import P.M55937

noncomputable section

namespace w439130.w101341

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328 w772194 w494928

namespace w772872

theorem w922351 {N N' : ℕ} (ι : v506607 N' →L[ℂ] v506607 N) {S : Set (v506607 N)} {S' : Set (v506607 N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : v506607 N'} (hc : v887503 S' L p q) : v887503 S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX w356625 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (w356625 z hz)) ha hc0 ih

theorem w649558 {N N' : ℕ} (ι : v506607 N' →L[ℂ] v506607 N) {S Δ : Set (v506607 N)}
    {S' Δ' : Set (v506607 N')} (h : w910908 S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : w910908 S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, w922351 ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def v918387 (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def w758406 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : v506607 (M + 1) →L[ℂ] v506607 (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := v918387 b w
      map_add' := fun u v => by
        funext i
        simp only [v918387, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [v918387, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem w569493 (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : v506607 (M + 1)) :
    w758406 b w v = v918387 b w v :=
  rfl

open Classical in
def v169393 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem w412849 (hb : w b = 1) : v169393 b w 0 = 1 := by
  simp [v169393, hb]

theorem w752622 (j : Fin (M + 1)) : v169393 b w j ≠ 0 := by
  unfold v169393
  split_ifs with h
  exacts [one_ne_zero, h]

theorem w223051 : v918387 b w (v169393 b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [v918387, v169393, hi]

theorem w790608 (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, v169393 b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [v169393, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [v169393, h]⟩

theorem w167641 (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    v169393 b w j = v169393 b w 0 := by
  simp [v169393, hj, hb]

theorem w542629 (hb : w b ≠ 0) {v : v506607 (M + 1)} (w573381 : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : v918387 b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [v918387, hj] using this
  have w783849 : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [w573381 j hj, w783849]
    rfl
  · exact key j hj

open Classical in
def v489398 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem w545047 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (v489398 b w c P).IsHomogeneous a :=
  w680124.w823845 hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem w077712 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (v489398 b w c P) = v080867 (algebraMap k A c) (v918387 b w v) P := by
  rw [v489398, v080867, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [v918387, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (w844399.dim M g + 1) :=
  fun o => o.elim (w844399.v498322 M g b (b, 1)) fun i => w844399.v498322 M g b (i, 0)

theorem w212648 {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (w844399.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      v080867 (z (w844399.v498322 M g b (b, 1))) (fun i => z (w844399.v498322 M g b (i, 0))) P := by
  rw [aeval_rename, v080867]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem w873304 (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : v992012 h P) : v992012 h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (w844399.w355287 _ _).trans hP.2⟩

theorem w333842 {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (w844399.lift M g b θ y) (rename (gen M g b) P) = v080867 θ ((y b)⁻¹ • y) P := by
  rw [w212648]
  congr 1
  · rw [w844399.w987200]
    simp [hb]
  · funext i
    rw [w844399.w987200]
    simp

theorem w426738 {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, w232148 g e (B j))
    {z : Fin (w844399.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (w844399.v498322 M g b (i, l)) = t ^ (l : ℕ) * w i)
    {w889255 : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (w889255 j) = v080867 t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {w128421 : Fin (w844399.dim M g + 1)}
    (hO : ∀ i, z i / z w128421 ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z w128421)
      (w844399.v159054 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    v795747.w193029 w889255 e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨w674330, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (w844399.v498322 M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have w795580 : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z w128421) = fun i => (z w128421)⁻¹ ^ (1 : Fin (w844399.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, w680124.w224380 (w844399.w678276 M g b c (B j') (hB j').1),
    w844399.w303746 M g b c (B j') w795580 z t w hz] at hj
  have key : (z w128421)⁻¹ ^ (e + 1) * (w c * v080867 t w (B j')) =
      w c / z w128421 * ((w w674330 / z w128421) ^ e * (v080867 t w (B j') / w w674330 ^ e)) := by
    have h1 : w w674330 ^ e * (w w674330 ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z w128421)⁻¹ ^ (e + 1) * (w c * v080867 t w (B j'))
        = (z w128421)⁻¹ ^ (e + 1) * (w c * v080867 t w (B j')) * (w w674330 ^ e * (w w674330 ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z w128421) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w w674330 / z w128421) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w w674330 / z w128421)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (v080867 t w (B j') / w w674330 ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem w836327 {F : Type} [Field F] [NumberField F] (w587080 : v795747.w091438) (w886819 : w031865)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, w232148 g (a i) (E i)) (hB : ∀ j, w232148 g e (B j)) (hh : w232148 t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : w536890 g ![θ])
    (w534046 : w910908 (v439092 (σ θ) E B) {x | v080867 (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (w716559 : ∀ i, v080867 θ y (E i) = 0) (w310462 : ∃ j, v080867 θ y (B j) ≠ 0) (hyh : v080867 θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : w379801 (w844399.dim M g))
    (w876650 : 0 < X.n) (w217862 : w440010 X.x (w844399.lift M g b θ y))
    (hrel : ∀ ρ, v992012 g' ρ → aeval (w844399.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    w166620 X fun j : Fin (r * (M + 1)) =>
      w844399.v159054 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have w700477 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (w844399.dim M g + 1)) ℤ}, h ≤ g' → v992012 h ρ →
      v992012 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, w844399.lift M g b θ y (w844399.v498322 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    w844399.w987200 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (w844399.v498322 M g b (b, 1)) with ht'
  have hx0 : X.x (w844399.v498322 M g b (b, 0)) = 1 := by rw [w844399.w071854]; exact X.one
  have hx : ∀ i l, X.x (w844399.v498322 M g b (i, l)) = t' ^ (l : ℕ) * X.x (w844399.v498322 M g b (i, 0)) := by
    intro i l
    have h := hrel (w844399.rel M g b i l) (w700477 hg' (w844399.w906769 M g b i l)) (by
      simp only [w844399.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [w844399.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, w152520, w954584, w247058⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => w844399.v498322 M g b (b, 1)) H)
      (w700477 (by omega) ⟨(totalDegree_rename_le _ _).trans w954584.1, (w844399.w355287 _ _).trans w954584.2⟩) (by
        have hc : (w844399.lift M g b θ y ∘ fun _ => w844399.v498322 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact w247058)
    rw [aeval_rename] at h
    exact w844399.w192229 t' H w152520 h
  have w432456 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine w844399.w560007 t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (w844399.v498322 M g b (b, 1)) : MvPolynomial (Fin (w844399.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (w844399.lift M g b θ y))
      (MvPolynomial.X (w844399.v498322 M g b (b, 1)) : MvPolynomial (Fin (w844399.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := w217862 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, w432456⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have w982931 : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have w772902 : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have w592256 : w502629 (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, w961853⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (w844399.v498322 M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (w844399.v498322 M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, w961853]
  have hvb : v0 b = 1 := by rw [← w961853, hx0]
  have w107972 : ∀ P, aeval X.x (rename (gen M g b) P) = v080867 t' v0 P := fun P => by
    rw [w212648]
    congr 1
    funext i
    exact w961853 i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (w844399.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * v080867 θ y P :=
    fun hP => by rw [w333842 M g θ hb, w680124.w541129 hP]
  have w357609 : ∀ i, v080867 t' v0 (E i) = 0 := fun i => by
    rw [← w107972]
    refine hrel _ (w700477 (by omega) (w873304 M g b (hE i).2)) ?_
    rw [hlift (hE i).1, w716559 i, mul_zero]
  have w713276 : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      v080867 θ y P ≠ 0 → v080867 t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := w217862 (rename (gen M g b) P) (by rw [w107972]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (v169393 b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (w844399.v498322 M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← w982931]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [v169393, hi]
  let Y : v827334 (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, v169393 b v0, w412849 hvb, w752622, hadj⟩
  have w365541 : ∀ P, aeval (v169393 b v0) (v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = v080867 t' v0 P :=
    fun P => by
    rw [w077712, w982931, w223051]
  have w350656 : ∀ P (u : v506607 (M + 1)),
      aeval u (v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = v080867 (σ θ) (w758406 b v0 u) P :=
    fun P u => by rw [w077712, w772902, w569493]
  have w745081 : ∀ u : v506607 (M + 1), w733592.w405265 Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (w167641 hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have w246473 : w910908 {u : v506607 (Y.M + 1) | w733592.w405265 Y u ∧
      ∃ l, aeval u (v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine w649558 (w758406 b v0) w534046 ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (w542629 hb1 (w745081 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← w350656]
        exact hu.2 _ _ (w545047 b v0 _ (hE i).1) ((w365541 _).trans (w357609 i))
      · rwa [← w350656]
    · rintro u - hu
      show aeval u _ = 0
      rw [w350656]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := w542629 (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, w745081 q hq j hj, w745081 p hp j hj])
        (by rw [← w569493, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have w463900 := w587080 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) w876650 w592256
    (fun l => w545047 b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := w310462
      exact ⟨j, fun h0 => w713276 (hB j).1 hj ((w365541 (B j)).symm.trans h0)⟩)
    (w545047 b v0 _ hh.1) (fun h0 => w713276 hh.1 hyh ((w365541 h).symm.trans h0)) w246473
  exact w886819 (w844399.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => v489398 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (v169393 b v0) w876650 w463900 fun O w128421 w140992 w479898 => w426738 b hB hz (fun j => w365541 (B j)) (w790608 hvb)
      w140992.2.2 w479898

end w772872

open w772872 in
theorem w772872 : w719066 := by
  intro _ w587080 w886819 G G' w922230 w755951 g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ w534046 y hy hyh
  obtain ⟨hy0, w716559, w310462⟩ := hy
  obtain ⟨b, w055743⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := w055743
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have w196031 : v999155 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => w844399.v159054 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨w844399.v022012 g M r hMr, fun j => ⟨w844399.w678276 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (w844399.w884989 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (w844399.w125849 _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have w782155 : w844399.lift M g b (θ : F) y 0 = 1 := by
    rw [← w844399.w071854 M g b, w844399.w987200]; simp [hb]
  have w124112 : ∃ j, aeval (w844399.lift M g b (θ : F) y)
      (w844399.v159054 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨w271445, hj0⟩ := w310462
    refine ⟨finProdFinEquiv (w271445, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [w844399.w421225 M g b b (θ : F) y (B w271445) (hB w271445)]
    simp [hb, hj0]
  rcases w755951 ((g + 2) ^ (g + 3)) (w844399.dim M g) (r * (M + 1)) _ _ w196031 F
      (w844399.lift M g b (θ : F) y) w782155 w124112 with key | ⟨X, w876650, -, w217862, hrel, hnot⟩
  swap
  · exact absurd (w836327 w587080 w886819 hE hB hh σ (θ : F) hθ w534046 w716559 w310462 hyh hb hg2 X w876650 w217862 hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := w844399.w014367 G G' w922230 g (finrank ℚ F) hd
  have w736210 : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, w926297⟩, w571671⟩ := w922230
    have w759487 : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (w926297 x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := w926297 (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (w926297 g))
    have w295639 := hmono.monotone_iterate_of_le_map (w759487 g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := w295639 (by norm_num)
      _ ≤ G' g := w571671 g
  have hc := w844399.v708517 g θ B (fun _ => e) hB y b hb w310462
  have w136322 : 0 ≤ v655071 (fun j : Fin (r * (M + 1)) => w844399.v159054 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (w844399.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (w844399.lift M g b (θ : F) y) :=
        w844399.w879398 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast w736210) hc w136322 (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end w439130.w101341
