module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open Polynomial IntermediateField

namespace w338033

theorem w738680 {P K Φ : Type} [CommRing P] [Field K] (i : P →+* K) (θ : K) (W : P[X])
    (hW : ∀ e : P[X], e.eval₂ i θ = 0 ↔ W ∣ e) {dl : P} (hdl : i dl ≠ 0) {el : Φ → P[X]} {f : Φ → K}
    (hf : ∀ φ, i dl * f φ = (el φ).eval₂ i θ) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* K) (c : P →+* A) (x : Φ → A), Function.Injective ι ∧
      (∀ p, ι (c p) = i p) ∧ (∀ φ, ι (x φ) = f φ) ∧ ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S),
        IsUnit (i' dl) → W.eval₂ i' θ' = 0 → (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') →
        ∃ ρ : A →+* S, (∀ p, ρ (c p) = i' p) ∧ ∀ φ, ρ (x φ) = v φ := by
  have key : ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S), IsUnit (i' dl) → W.eval₂ i' θ' = 0 →
      (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') → ∃ ρ : Localization.Away (AdjoinRoot.of W dl) →+* S,
        (∀ e, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W e)) = e.eval₂ i' θ') ∧
        ∀ φ, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W (el φ)) *
          IsLocalization.Away.invSelf (AdjoinRoot.of W dl)) = v φ := by
    intro S _ i' θ' v h₁ h₂ h₃
    have hu : IsUnit (AdjoinRoot.lift i' θ' h₂ (AdjoinRoot.of W dl)) := by rwa [AdjoinRoot.lift_of]
    refine ⟨IsLocalization.Away.lift _ hu, fun e => by rw [IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk], fun φ => ?_⟩
    have := congrArg (IsLocalization.Away.lift (S := Localization.Away (AdjoinRoot.of W dl)) _ hu)
      (IsLocalization.Away.mul_invSelf (AdjoinRoot.of W dl))
    rw [map_mul, map_one, IsLocalization.Away.lift_eq, AdjoinRoot.lift_of] at this
    rw [map_mul, IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk, ← h₃, mul_right_comm, this, one_mul]
  obtain ⟨ι, h₁, h₂⟩ := key K i θ f hdl.isUnit ((hW W).2 dvd_rfl) hf
  refine ⟨_, inferInstance, ι, (algebraMap (AdjoinRoot W) _).comp (AdjoinRoot.of W), _,
    (injective_iff_map_eq_zero ι).2 fun z hz => ?_, fun p => (h₁ (C p)).trans (eval₂_C _ _), h₂,
    fun S _ i' θ' v a₁ a₂ a₃ => (key S i' θ' v a₁ a₂ a₃).imp fun ρ h => ⟨fun p => (h.1 (C p)).trans (eval₂_C _ _), h.2⟩⟩
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.of W dl)) z
  obtain ⟨e, rfl⟩ := AdjoinRoot.mk_surjective a
  have h0 := congrArg ι h
  rw [map_mul, hz, zero_mul, h₁] at h0
  rw [AdjoinRoot.mk_eq_zero.2 ((hW e).1 h0.symm), map_zero] at h
  exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 h

variable {s : ℕ}

theorem w954359 : Function.Injective (v671116 (s := s)) := fun a b h =>
  IsFractionRing.injective (w222586 s) (w932981 s) ((algebraMap (w932981 s) (w384117 s)).injective (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h))

theorem w219833 (y : w658516 s) (q : (w222586 s)[X]) : ((aeval y q : w658516 s) : w384117 s) = aeval (y : w384117 s) q :=
  (aeval_algHom_apply (integralClosure (w222586 s) (w384117 s)).val y q).symm

theorem w098127 (y : w658516 s) :
    minpoly (w932981 s) (y : w384117 s) = (minpoly (w222586 s) y).map (algebraMap (w222586 s) (w932981 s)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) y.2]
  exact congrArg _ (minpoly.algebraMap_eq Subtype.val_injective y)

theorem w726195 {y : w658516 s} {q : (w222586 s)[X]} (h : aeval y q = 0) : minpoly (w222586 s) y ∣ q := by
  refine (map_dvd_map _ (IsFractionRing.injective (w222586 s) (w932981 s))
    (minpoly.monic (integralClosure.isIntegral y))).1 ?_
  rw [← w098127]
  exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, ← w219833, h]; rfl)

theorem w632665 {y : w658516 s} {ν : w222586 s}
    (h : ∃ e : (w222586 s)[X], aeval y (minpoly (w222586 s) y).derivative * aeval y e = v671116 (ν ^ 2)) :
    ∃ e q : (w222586 s)[X], q * minpoly (w222586 s) y + e * (minpoly (w222586 s) y).derivative = C (ν ^ 2) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, hq⟩ := w726195 (y := y) (q := C (ν ^ 2) - (minpoly (w222586 s) y).derivative * e)
    (by rw [map_sub, map_mul, aeval_C, he, sub_self])
  exact ⟨e, q, by linear_combination -hq⟩

theorem v263823 (hR : w567295) (Θ : w658516 s) (e : (w222586 s)[X]) (χ : w658516 s →+* ℂ) {c : ℂ}
    (hc : ((minpoly (w222586 s) (aeval Θ e)).map (χ.comp v671116)).IsRoot c) :
    ∃ ϑ, ((minpoly (w222586 s) Θ).map (χ.comp v671116)).IsRoot ϑ ∧ c = e.eval₂ (χ.comp v671116) ϑ := by
  obtain ⟨w, hw, rfl⟩ := hR s ((minpoly (w222586 s) (aeval Θ e)).map v671116) χ c
    ((minpoly.monic (integralClosure.isIntegral _)).map _) (by rwa [Polynomial.map_map])
  rw [IsRoot, eval_map, ← aeval_def] at hw
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := w932981 s) (x := (w : w384117 s))
    (Algebra.IsAlgebraic.isAlgebraic ((aeval Θ e : w658516 s) : w384117 s))
    (by rw [w098127, aeval_map_algebraMap, ← w219833, hw]; rfl)
  obtain ⟨w223361, w755122⟩ : ∃ w223361 : w658516 s, (w223361 : w384117 s) = τ Θ :=
    ⟨⟨τ Θ, IsIntegral.map (τ.restrictScalars (w222586 s)).toAlgHom Θ.2⟩, rfl⟩
  have conj : ∀ q : (w222586 s)[X], ((aeval w223361 q : w658516 s) : w384117 s) = τ (aeval Θ q : w658516 s) := fun q => by
    rw [w219833, w219833, w755122]
    exact aeval_algHom_apply (τ.restrictScalars (w222586 s)) _ q
  have ev : ∀ q : (w222586 s)[X], q.eval₂ (χ.comp v671116) (χ w223361) = χ (aeval w223361 q) := fun q => by
    rw [aeval_def, hom_eval₂]
  refine ⟨χ w223361, ?_, by rw [ev, Subtype.ext ((conj e).trans hτ)]⟩
  have : aeval w223361 (minpoly (w222586 s) Θ) = 0 := Subtype.ext (by rw [conj, minpoly.aeval]; exact map_zero τ)
  rw [IsRoot, eval_map, ev, this, map_zero]

theorem w897154 (hH : w287648) {X c : ℕ} (hX : 2 ≤ X) {ι : Type} (t : Finset ι) {y : ι → w658516 s}
    (h : ∀ i, v489348 X c (y i)) : v489348 X (t.card * c) (∏ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun χ r _ _ => by simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hH s X _ _ _ _ hX).2.2.2.1 (h a) ih
end w338033
open w338033

def w406237 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  let b₁ := b + 2 * (b * b + b) + b * (2 * (b * b + b))
  let b₂ := G b₁ + b₁
  (b + 1) * ((b + 1) * (b₂ + b * G b₂))

theorem w070716 (hH : w287648) (hR : w567295) (hC : w740872) (hM : w999631) {G G' : ℕ → ℕ}
    (hG : w009733 G) (hG' : ∀ b, w406237 G b ≤ G' b) : w971394 G' := by
  classical
  intro X b s Φ _ Θ f hX hs hΦ hΘ w795580 hf
  have hn := hG' b
  simp only [w406237] at hn
  generalize G' b = n at hn ⊢
  have int : IsIntegral (w932981 s) (Θ : w384117 s) := Algebra.IsIntegral.isIntegral _
  have fin := adjoin.finiteDimensional int
  have rk : Module.finrank (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯ ≤ b := by
    rw [adjoin.finrank int, w098127]
    exact natDegree_map_le.trans w795580
  have mono : ∀ {a a' : ℕ} {y : w658516 s}, v489348 X a y → a ≤ a' → v489348 X a' y := fun {a a' y} => (hH s X a a' y y hX).1
  have mul : ∀ {a a' : ℕ} {y y' : w658516 s}, v489348 X a y → v489348 X a' y' → v489348 X (a + a') (y * y') :=
    fun {a a' y y'} => (hH s X a a' y y' hX).2.2.2.1
  have w696000 : ∀ {a : ℕ} {P : w222586 s}, v721114 X a P → v489348 X a (v671116 P) := fun {a P} => (hH s X a a 0 0 hX).2.2.2.2.1 P
  have w942729 : ∀ {a : ℕ} {P : w222586 s}, v721114 X a P → a ≤ n → v721114 X n P := fun h ha =>
    ⟨h.1.trans ha, h.2.trans (Nat.pow_le_pow_right (by omega) ha)⟩
  have w453116 : ∀ {a : ℕ} {q : (w222586 s)[X]}, w901085 X a q → a ≤ n → w901085 X n q := fun h ha =>
    ⟨h.1.trans ha, fun k => w942729 (h.2 k) ha⟩
  have base : ∀ P : w222586 s, ((v671116 P : w658516 s) : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ := fun P =>
    (algebraMap (w222586 s) (w932981 s)⟮(Θ : w384117 s)⟯ P).2
  choose y z w258636 w622489 hy hz z0 hyz using hf
  choose P z' w153015 hP P0 hP' hz' using fun φ => (hM X b b s _ (z φ) (w622489 φ) hX rk (hz φ)).2.2.2
  generalize 2 * (b * b + b) = c at hn hP' hz'
  have prod : ∀ {a : ℕ} (t : Finset Φ) {Q : Φ → w222586 s}, (∀ φ, v489348 X a (v671116 (Q φ))) →
      v489348 X (b * a) (v671116 (∏ φ ∈ t, Q φ)) := fun t Q h => by
    rw [map_prod]
    exact mono (w897154 hH hX t h) (Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans hΦ))
  have hY := fun φ => mul (mul (hy φ) (hz' φ)) (prod (Finset.univ.erase φ) hP')
  have w910918 : ∀ φ, ((y φ * z' φ * v671116 (∏ ψ ∈ Finset.univ.erase φ, P ψ) : w658516 s) : w384117 s) ∈
    (w932981 s)⟮(Θ : w384117 s)⟯ := fun φ => mul_mem (mul_mem (w258636 φ) (w153015 φ)) (base _)
  have w895930 := mono (prod Finset.univ hP') (Nat.le_add_left _ (b + c))
  have l₁ : b ≤ b + c + b * c := by omega
  generalize b + c + b * c = b₁ at hn hY w895930 l₁
  obtain ⟨ν, w095620, νs, w845176, hν⟩ := hG X b₁ s Θ hX (hs.trans l₁) (mono hΘ l₁) (w795580.trans l₁)
  choose el w937140 w298783 using fun φ => hν _ (w910918 φ) (hY φ)
  have hw : ∀ φ, v489348 X (G b₁ + b₁) (aeval Θ (el φ)) := fun φ => w298783 φ ▸ mul (w696000 νs) (hY φ)
  have w965897 : ∀ φ, ((aeval Θ (el φ) : w658516 s) : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ := fun φ =>
    w298783 φ ▸ mul_mem (base ν) (w910918 φ)
  have hdl : v489348 X (G b₁ + b₁) (v671116 (ν * ∏ φ, P φ)) := by
    rw [map_mul]
    exact mul (w696000 νs) w895930
  have l₂ : b ≤ G b₁ + b₁ ∧ G b₁ ≤ G b₁ + b₁ := by omega
  generalize G b₁ + b₁ = b₂ at hn hw hdl l₂
  have w383109 := fun φ => hM X b₂ b s _ _ (w965897 φ) hX rk (hw φ)
  choose μ w310890 μs w483478 _ using fun φ => hG X b₂ s _ hX (hs.trans l₂.1) (hw φ) ((w383109 φ).2.1.trans l₂.1)
  have hδ : v489348 X (b₂ + b * G b₂) (v671116 (ν * (∏ φ, P φ) * ∏ φ, μ φ)) := by
    rw [map_mul]
    exact mul hdl (prod _ fun φ => w696000 (μs φ))
  have l₃ : b₂ ≤ b₂ + b * G b₂ := Nat.le_add_right _ _
  generalize b₂ + b * G b₂ = b₃ at hn hδ l₃
  have n₁ : b₃ + s * b₃ ≤ n := le_trans (by nlinarith [Nat.mul_le_mul_right b₃ hs, Nat.zero_le (b * (b * b₃))]) hn
  have n₂ : ∀ a ≤ b₃, (s + 1) * (b * a + b) ≤ n := fun a ha => le_trans (Nat.mul_le_mul (by omega)
    (by nlinarith [Nat.mul_le_mul_left b ha, l₂.1.trans l₃])) hn
  have w761923 : ν * ∏ φ, P φ ≠ 0 := mul_ne_zero w095620 (Finset.prod_ne_zero_iff.2 fun φ _ => P0 φ (z0 φ))
  have rel : ∀ φ, ((v671116 (ν * ∏ φ, P φ) : w658516 s) : w384117 s) * (f φ : w384117 s) = (aeval Θ (el φ) : w658516 s) :=
    fun φ => by
      rw [← w298783, ← Finset.mul_prod_erase _ P (Finset.mem_univ φ), map_mul, map_mul, hP]
      simp only [MulMemClass.coe_mul]
      rw [← hyz]
      ring
  have ev : ∀ e : (w222586 s)[X], ((e.eval₂ (algebraMap (w222586 s) (w932981 s)⟮(Θ : w384117 s)⟯)
      (AdjoinSimple.gen (w932981 s) (Θ : w384117 s)) : (w932981 s)⟮(Θ : w384117 s)⟯) : w384117 s) =
      (aeval Θ e : w658516 s) := fun e => by
    rw [w219833]
    exact hom_eval₂ e _ (algebraMap (w932981 s)⟮(Θ : w384117 s)⟯ (w384117 s)) _
  obtain ⟨A, _, ι, c', x, inj, h₁, h₂, h₃⟩ := w738680 (algebraMap (w222586 s) (w932981 s)⟮(Θ : w384117 s)⟯)
    (AdjoinSimple.gen (w932981 s) (Θ : w384117 s)) (minpoly (w222586 s) Θ)
    (fun e => ⟨fun h => w726195 (Subtype.ext (by rw [← ev, h]; rfl)), fun ⟨q, hq⟩ => Subtype.ext (by
      rw [ev, hq, map_mul, minpoly.aeval, zero_mul]; rfl)⟩)
    (dl := ν * ∏ φ, P φ) (fun h => w761923 (w954359 (Subtype.ext ((congrArg Subtype.val h).trans
      (by rw [map_zero]; rfl))))) (el := el) (f := f) fun φ => Subtype.ext ((rel φ).trans (ev _).symm)
  refine ⟨{
    dl := ν * ∏ φ, P φ
    δ := ν * (∏ φ, P φ) * ∏ φ, μ φ
    el := el
    small := ⟨w942729 (hC X _ s _ hX (mono hdl l₃)).2.2 n₁, w942729 (hC X _ s _ hX hδ).2.2 n₁,
      w453116 (hM X b b s _ Θ (mem_adjoin_simple_self _ _) hX rk hΘ).1 (n₂ b (l₂.1.trans l₃)),
      fun φ => ⟨w453116 (w937140 φ) (by omega), w453116 (w383109 φ).1 (n₂ b₂ l₃)⟩⟩
    ne := ⟨mul_ne_zero w761923 (Finset.prod_ne_zero_iff.2 fun φ _ => w310890 φ), dvd_mul_right _ _⟩
    rel := rel
    A := A
    ι := ι
    inj := inj
    T := fun i => c' (MvPolynomial.X i)
    x := x
    lift := ⟨fun i => h₁ _, h₂⟩
    spec := fun S _ T ϑ v a₁ a₂ a₃ => ⟨?_, fun φ => ?_, (h₃ S _ ϑ v a₁ a₂ a₃).imp fun ρ h =>
      ⟨fun i => (h.1 _).trans (MvPolynomial.aeval_X T i), h.2⟩⟩
    sep := fun χ hχ φ => ⟨?_, fun c hc => v263823 hR Θ _ χ hc⟩ }⟩
  · obtain ⟨e, q, h⟩ := w632665 w845176
    have := congrArg (eval₂ (MvPolynomial.aeval T).toRingHom ϑ) h
    rw [eval₂_add, eval₂_mul, eval₂_mul, a₂, mul_zero, zero_add, eval₂_C, map_pow] at this
    rw [map_mul] at a₁
    exact isUnit_of_mul_isUnit_right (this ▸ (isUnit_of_mul_isUnit_left a₁).pow 2)
  · obtain ⟨q, hq⟩ := w726195 (y := Θ) (q := (minpoly (w222586 s) (aeval Θ (el φ))).comp (el φ))
      (by rw [aeval_comp, minpoly.aeval])
    rw [← eval₂_comp, hq, eval₂_mul, a₂, zero_mul]
  · obtain ⟨e, q, h⟩ := w632665 (w483478 φ)
    have h0 : χ.comp v671116 (μ φ ^ 2) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (ne_zero_of_dvd_ne_zero hχ
        (map_dvd (χ.comp v671116) ((Finset.dvd_prod_of_mem μ (Finset.mem_univ φ)).mul_left _)))
    have := congrArg (Polynomial.map (χ.comp v671116)) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at this
    refine ⟨C (χ.comp v671116 (μ φ ^ 2))⁻¹ * q.map (χ.comp v671116), C (χ.comp v671116 (μ φ ^ 2))⁻¹ * e.map (χ.comp v671116), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ h0, C_1]

theorem w468054 : w528922 := by
  rintro _ hH _ _ _ hR hC hM ⟨G, hG⟩
  exact ⟨w406237 (partialSups G), fun G' _ h =>
    w070716 hH hR hC hM (hG _ (partialSups G).monotone (le_partialSups G)) h⟩

end w439130.w966260.w930355
