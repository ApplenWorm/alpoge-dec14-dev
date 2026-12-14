module
public import P.M00923
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w966260.v542217 w439130.V.w618655

abbrev w066971 (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev w867636 (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace w066971
variable {ζ φ : Type}

abbrev w629350 (f : φ × Bool) (s : Bool) : w066971 ζ φ := .inl (f, s)
abbrev w053541 (f : φ × Bool) (s : Bool) (i : ζ) : w066971 ζ φ := .inr (.inl (f, s, i))
abbrev w089361 (f : φ × Bool) : w066971 ζ φ := .inr (.inr (.inl f))
abbrev w667713 (f : φ × Bool) : w066971 ζ φ := .inr (.inr (.inr (.inl f)))
abbrev w696722 : w066971 ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev w644101 : w066971 ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev w085525 : w066971 ζ φ := .inr (.inr (.inr (.inr 2)))

end w066971

namespace w867636
variable {ι φ : Type}

abbrev w603755 (l : ι) : w867636 ι φ := .inl l
abbrev w152091 (f : φ) : w867636 ι φ := .inr (.inl f)
abbrev w670252 (f : φ × Bool) (s : Bool) : w867636 ι φ := .inr (.inr (.inl (f, s)))
abbrev w174626 : w867636 ι φ := .inr (.inr (.inr 0))
abbrev w221581 : w867636 ι φ := .inr (.inr (.inr 1))

end w867636

open w066971 w867636

variable {ι ζ φ : Type} [Fintype φ]

def w030991 (A : ℕ) : MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (w089361 f)) * X (.inl (w629350 f true)) ^ A * X (.inr (w152091 f.1))

abbrev w953247 (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def w222189 (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    w953247 ζ φ → MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ
  | .inl f => X (.inr (w152091 f)) * X (.inr (w603755 (β f))) - 1
  | .inr (.inl q) => X (.inl (w629350 q.1 q.2)) * X (.inr (w670252 q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl w644101) * X (.inr w174626) - 1
  | .inr (.inr (.inl true)) => X (.inr w221581) * w030991 A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (w053541 q.1 q.2.1 q.2.2)) -
      X (.inl (w629350 q.1 q.2.1)) * X (.inr (w603755 (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl w644101) * w030991 A - X (.inl w696722) *
      (∑ f : φ × Bool, X (.inl (w667713 f)) * X (.inl (w629350 f false)) ^ A *
        X (.inr (w152091 f.1)) + X (.inl w085525) * w030991 A)

def w411201 (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) :=
  rename (fun l => Sum.inr (w603755 l)) '' S ∪ Set.range (w222189 z β A)

theorem w981829 {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    w604488 (Ideal.span T) x ↔ w922406 T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem w859279 {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : w066971 ζ φ ⊕ w867636 ι φ → R) :
    w922406 (w411201 S z β A) x ↔
      w922406 S (fun l => x (.inr (w603755 l))) ∧ ∀ r, aeval x (w222189 z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem w074873 {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : w922406 S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (w423507 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    w922406 (w411201 S z β A)
      (Sum.elim (fun l : w066971 ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have w143865 : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have w646646 : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (w859279 _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : w066971 ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (w030991 A : MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) = Θ := by
    simp [w030991, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [w222189, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [w143865]
  · simp [w646646]
  · simp [w423507]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem w390454 (l : L) :
    (w317477 p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : v973332 fun _ : L => 2) := by
  simp [w317477]
  rfl

private def w516845 (p : ℕ) (K : Type) [Field K] (l : L) : v129527 K fun _ : L => 2 :=
  (w317477 p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem w117167 [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : w300491 p L S)
    (l : L) : ev K _ x (w516845 p K l) = (x l).coeff 0 ^ p := by
  rw [w516845, map_pow, w390454]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem w465393 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    w516845 p K l ∈ w271546 p (fun _ : L => 2) K ω (ω l) := by
  refine w606670.2 fun a ha => ?_
  have w573381 : a ∈ (X (⟨(l, 0), two_pos⟩ : v973332 fun _ : L => 2) ^ p : v129527 K fun _ : L => 2).support := by
    rwa [w516845, w390454] at ha
  rw [support_X_pow] at w573381
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 w573381]
  unfold v957260
  erw [Finsupp.weight_single]
  simp only [w269440, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem w941927 [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : v129527 K fun _ : L => 2} (hQ : Q ∈ w548977 p (fun _ : L => 2) K 1 γ) :
    Q ∈ w271546 p (fun _ : L => 2) K ω (s * γ) := by
  refine w606670.2 fun a ha => (w946431 h a).trans_eq ?_
  rw [← w423200.1 hQ a ha, v957260, v957260, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem w333856 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : v129527 K fun _ : L => 2}
    (hQ : Q ∈ w271546 p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ w271546 p (fun _ : L => 2) K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

end degrees

private def w097324 (f : φ × Bool) (s : Bool) : Option ζ → w066971 ζ φ :=
  fun o => o.elim (w629350 f s) (w053541 f s)

omit [Fintype φ] in
private theorem w695174 (f : φ × Bool) (s : Bool) :
    Function.Injective (w097324 (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [w097324]

private theorem v467074 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open w080701 (w702044) in
theorem w053598 [Finite ζ] (w564485 : v483322) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (w694793 : w129244 (Ideal.span S) z β k) {k' : ℕ}
    {τ : w066971 ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (w925897 : ∀ f, τ (w629350 f true) ≤ s ∧ ∀ i, τ (w053541 f true i) ≤ s)
    (w311129 : ∀ f, τ w644101 + τ (w089361 f) + 2 * k * s ≤ γ) :
    w425203 (Ideal.span (w411201 S z β (2 * k))) w696722 k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have w773021 : v462320 p (w702044 p) 2 := (w564485 p (w702044 p) 2).2.2.2.2
  have w345046 : w455595 p (w702044 p) 2 := (w564485 p (w702044 p) 2).2.2.2.1
  let w202979 : WittVector p (w702044 p) →+* w702044 p := (frobenius (w702044 p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, w202979 a = a.coeff 0 ^ p := fun a => by
    simp [w202979, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p), aeval x (w030991 (2 * k)) =
      ∑ f : φ × Bool, x (.inl (w089361 f)) * x (.inl (w629350 f true)) ^ (2 * k) *
        x (.inr (w152091 f.1)) := fun x => by
    simp [w030991]
  have w828552 : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p),
      w604488 (Ideal.span (w411201 S z β (2 * k))) x →
      w604488 (Ideal.span S) (fun l => x (.inr (w603755 l))) ∧
      (∀ f s, x (.inl (w629350 f s)) * x (.inr (w670252 f s)) = 1) ∧
      (∀ f, x (.inr (w152091 f)) * x (.inr (w603755 (β f))) = 1) ∧
      (∀ f s i, x (.inl (w053541 f s i)) =
        x (.inl (w629350 f s)) * x (.inr (w603755 (z f.1 i)))) ∧
      x (.inl w644101) * x (.inr w174626) = 1 ∧
      x (.inr w221581) * aeval x (w030991 (2 * k)) = 1 ∧
      x (.inl w644101) * aeval x (w030991 (2 * k)) = x (.inl w696722) *
        (∑ f : φ × Bool, x (.inl (w667713 f)) * x (.inl (w629350 f false)) ^ (2 * k) *
          x (.inr (w152091 f.1)) + x (.inl w085525) * aeval x (w030991 (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (w859279 x).1 ((w981829 _ x).1 hx)
    refine ⟨(w981829 _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [w222189, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [w222189, sub_eq_zero] using h (.inl f)
    · simpa [w222189, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [w222189, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [w222189, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [w222189, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p),
      w604488 (Ideal.span (w411201 S z β (2 * k))) x →
      ∀ f, (x (.inr (w603755 (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    v467074 ((mul_comm _ _).trans ((w828552 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, w914978, w941112, w802492⟩ := w694793 p hkp _ (w828552 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' w480605 w853194 w378128 using fun f => w773021 k (R f) two_pos (w914978 f)
  let Q : φ × Bool → Bool → v129527 (w702044 p) fun _ : w066971 ζ φ => 2 :=
    fun f s => pull p (w702044 p) 2 (w097324 f s) (R' f.1)
  have w327008 : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p),
      w604488 (Ideal.span (w411201 S z β (2 * k))) x → ∀ f s,
      ev (w702044 p) _ (fun l => x (.inl l)) (Q f s) =
        w202979 (x (.inl (w629350 f s))) ^ (2 * k) * w202979 (x (.inr (w152091 f.1))) *
          w011551 p z β R (fun l => x (.inr (w603755 l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, w528517, w728137, -⟩ := w828552 x hx
    have hb := congrArg w202979 (w528517 f.1)
    rw [map_mul, map_one] at hb
    have h1 := (w345046 _ (w695174 (ζ := ζ) f s)).2.2.1 (w702044 p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := w378128 f.1 (w702044 p) ((fun l => x (.inl l)) ∘ w097324 f s)
      (fun i => x (.inr (w603755 (z f.1 i)))) (v467074 (hden f s)) (w728137 f s)
    have w651705 : ∀ c b t e : w702044 p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (w702044 p) _ (fun l => x (.inl l)) (pull p (w702044 p) 2 (w097324 f s) (R' f.1)) = _
    rw [h1, h2, w011551, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact w651705 _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (w828552 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p),
      w604488 (Ideal.span (w411201 S z β (2 * k))) x →
      ∀ (c : φ × Bool → w066971 ζ φ) (s : Bool),
      ev (w702044 p) _ (fun l => x (.inl l)) (∑ f, w516845 p (w702044 p) (c f) * Q f s) =
        (∑ f : φ × Bool, w202979 (x (.inl (c f))) * w202979 (x (.inl (w629350 f s))) ^ (2 * k) *
          w202979 (x (.inr (w152091 f.1)))) *
          w011551 p z β R (fun l => x (.inr (w603755 l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, w117167, ← hbw, w327008 x hx f s,
      w802492 _ (w828552 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have w126734 : ∀ x : w300491 p (w066971 ζ φ ⊕ w867636 ι φ) (w702044 p),
      w202979 (aeval x (w030991 (2 * k))) = ∑ f : φ × Bool, w202979 (x (.inl (w089361 f))) *
        w202979 (x (.inl (w629350 f true))) ^ (2 * k) * w202979 (x (.inr (w152091 f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have w979665 : ∀ f, Q f true ∈ w271546 p _ (w702044 p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (w345046 _ (w695174 f true)).1 τ _ _ (w941927 (fun o => by
      cases o with
      | none => exact (w925897 f).1
      | some i => exact (w925897 f).2 i) (w480605 f.1))
  have w042527 : ∀ f s, Q f s ∈ w271546 p _ (w702044 p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (w345046 _ (w695174 f s)).1 1 _ _ (w941927 (fun _ => le_rfl) (w480605 f.1))
  have w079382 : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have w795580 : ∀ f s, w516845 p (w702044 p) (w089361 f) * Q f s ∈
      w271546 p _ (w702044 p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    w294710 (w465393 1 _) (w042527 f s)
  refine ⟨w516845 p _ w644101 * ∑ f, w516845 p _ (w089361 f) * Q f true,
    ∑ f, w516845 p _ (w667713 f) * Q f false +
      w516845 p _ w085525 * ∑ f, w516845 p _ (w089361 f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => w333856 (w294710 (w465393 τ _)
      (w294710 (w465393 τ _) (w979665 f))) ?_
    have := w311129 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => w333856 (w294710 (w465393 1 _) (w795580 f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      w333856 (w294710 (w465393 1 _) (w042527 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        w333856 (w294710 (w465393 1 _) (w795580 f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, w245098, hinv, -⟩ := w828552 x₀ hx₀
    have hM := congrArg w202979 w245098
    have hΘ := congrArg w202979 hinv
    rw [map_mul, map_one] at hM hΘ
    rw [w126734] at hΘ
    rw [map_mul, w117167, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (w941112 f₀))
  · intro x hx
    have hrel := congrArg w202979 (w828552 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, w126734] at hrel
    rw [map_mul, map_add, map_mul, w117167, w117167, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination w011551 p z β R (fun l => x (.inr (w603755 l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem w586498 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w002415 : v992012 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem w815197 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (w951798 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((w951798 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem w996726 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w989313 (a b c : σ) (A : ℕ) :
    v992012 (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := w248387 (w248387 (w721313 a)
    ((w951798 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (w721313 b) A)) (w721313 c)
  exact w586498 (by omega) h

private theorem w418337 {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, v992012 g (f i)) : v992012 (g + Fintype.card τ) (∑ i, f i) :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem w636149 {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : w292010 g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : w292010 g' (w411201 S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : v992012 (A + 2 + c)
      (w030991 A : MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) :=
    w418337 _ fun _ => w989313 _ _ _ A
  have w728137 : ∀ a b : w066971 ζ φ ⊕ w867636 ι φ, v992012 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => w248387 (w721313 a) (w721313 b)
  have hunit : ∀ a b : w066971 ζ φ ⊕ w867636 ι φ,
      v992012 g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    w586498 (by omega) (w815197 (w728137 a b) (w586498 (by omega) w002415))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact w586498 hg ((w951798 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact w586498 (by omega) (w815197 (w248387 (w721313 _) hθ)
      (w586498 (by omega) w002415))
  · exact w586498 (by omega) (w815197 (w586498 (by omega) (w721313 _))
      (w728137 _ _))
  · have hsum : v992012 (A + 2 + c) (∑ f : φ × Bool, X (.inl (w667713 f)) *
        X (.inl (w629350 f false)) ^ A * X (.inr (w152091 f.1)) :
          MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) :=
      w418337 _ fun _ => w989313 _ _ _ A
    have w952903 : v992012 (1 + (A + 2 + c)) (X (.inl w085525) * w030991 A :
        MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) := w248387 (w721313 _) hθ
    have w660186 := w996726 (w586498 (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) w952903
    have hU := w248387 (w721313 (σ := w066971 ζ φ ⊕ w867636 ι φ) (.inl w696722)) w660186
    have hM : v992012 (1 + (A + 2 + c)) (X (.inl w644101) * w030991 A :
        MvPolynomial (w066971 ζ φ ⊕ w867636 ι φ) ℤ) := w248387 (w721313 _) hθ
    have h := w815197 (w586498 (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [w222189]
    exact w586498 (by omega) h

omit [Fintype φ] in
theorem w655828 [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (w066971 ζ φ) + Fintype.card (w867636 ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end w439130.w250134.w618655
