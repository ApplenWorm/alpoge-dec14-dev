module
public import P.M52403
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w946554
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w069882 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : w536890 e t) : w536890 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, w586498 h hb, hz⟩

theorem w598539 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : w536890 e t) : w536890 e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem w359038 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : w364882.w730643 g I) : w364882.w730643 g' I := by
  obtain ⟨f, hf, w477261⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, w586498 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [v992012]⟩
  · obtain ⟨a, ha⟩ := w477261 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : w303889 𝒞 g}

theorem w587752 {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.v686540 s) : 𝓗.v686540 s' where
  w849280 := hS.w849280.trans h
  w382262 := ⟨fun f => w586498 h (hS.w382262.1 f), fun E => w586498 h (hS.w382262.2.1 E),
    fun a e e' c => w586498 h (hS.w382262.2.2.1 a e e' c), fun α => w586498 h (hS.w382262.2.2.2 α)⟩
  generated := w359038 h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, w069882 h hb, hI⟩

theorem w014760 {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.w636955 b s) : 𝓗.w636955 b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem w175912 {s s' : ℕ} (h : s ≤ s') {E : w198150} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {w107538 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : w597018 s E w a₀ T w107538 x v) : w597018 s' E w a₀ T w107538 x v where
  w002935 := ⟨hG.w002935.1.trans h, hG.w002935.2.1.trans h, fun l => w211533 h (hG.w002935.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  w312409 := hG.w312409

theorem w260890 {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : w440010 w w') : w440010 (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem w343922 {s : ℕ} {E : w198150} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {w107538 : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : w597018 s E w (.inl a₀) (.inl ∘ T) w107538 x v) :
    w597018 s E (w ∘ .inl) a₀ T w107538 (x ∘ .inl) (fun t => v t ∘ .inl) where
  w002935 := ⟨hG.w002935.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.w002935.2.1,
    fun l => hG.w002935.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  w312409 := by
    have := w260890 (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.w312409
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end w439130.w611278.w960669.w946554
