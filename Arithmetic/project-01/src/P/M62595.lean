import Mathlib
import P.M83831
import P.M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z

open w099071 (w528275 w974330 w687955 w340002)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev v895175 (β : Type) : Type := hyp.Germ β

def w812202 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : v895175 A →+* v895175 B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def w260469 : ℂ →+* v895175 ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def w141639 {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → v895175 ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : v895175 ℂ)

def w981450 (K0 : IntermediateField ℚ ℂ) (s : Set (v895175 ℂ)) : ℕ∞ :=
  letI : Algebra K0 (v895175 ℂ) := (w260469.comp (algebraMap K0 ℂ)).toAlgebra
  w211692.v857391 K0 s

def w546887 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def w885501 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (w812202 f)

def w602901 : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (v895175 C)

def w250662 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : v895175 F, Filter.Germ.map D f = 0 → ∃ c : v895175 C, w812202 (algebraMap C F) c = f

def w829262 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (v895175 C) (v895175 F) := (w812202 (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (v895175 C) (v895175 F) (v895175 F), ∀ f : v895175 F, D' f = Filter.Germ.map D f

def w143104 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : v895175 C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (w812202 (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : v895175 F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : v895175 C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def w637994 : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev w091487 : Type := Set.Ioo (0 : ℝ) 1

def w347464 : Set (w091487 → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : w091487, f t = F t}

def w964983 : Subalgebra ℂ (w091487 → ℂ) where
  carrier := w347464
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def w051291 (f : w091487 → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def v409239 (f : w091487 → ℂ) : w091487 → ℂ := fun t => deriv (w051291 f) t

def w576074 : Prop := IsDomain w964983

def w835537 : Prop := ∀ f ∈ w964983, f ≠ 0 → {t : w091487 | f t = 0}.Countable

def w694838 : Prop :=
  ∀ [IsDomain w964983], ∃ D : Derivation ℂ (FractionRing w964983) (FractionRing w964983),
    (∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = v409239 f ∧
      D (algebraMap w964983 (FractionRing w964983) f) = algebraMap w964983 (FractionRing w964983) g) ∧
    ∀ u : FractionRing w964983, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing w964983) c = u

def w032072 : Prop := ∀ f : w964983, (∃ s t : w091487, (f : w091487 → ℂ) s ≠ (f : w091487 → ℂ) t) → Transcendental ℂ f

def w141886 : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def w886707 : Prop :=
  ∀ z : w091487 → ℂ, z ∈ w964983 → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ w964983 ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ w964983 ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ w964983 ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ w964983 ∧
      (∀ s : w091487,
        let t : w091487 → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : w091487 → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : w091487 → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : w091487 → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        v409239 P s = v409239 t s * (P s ^ 2 - Q s) ∧ v409239 Q s = v409239 t s * (4 * (P s * Q s - R s)) ∧
          v409239 R s = v409239 t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            w211692.w178212 Q R s = w211692.w478872 (z s)) ∧
      ((∃ s s' : w091487, z s ≠ z s') → ∃ s s' : w091487, w211692.w478872 (z s) ≠ w211692.w478872 (z s'))

def v999912 : Prop :=
  ∀ z w : w091487 → ℂ, z ∈ w964983 → w ∈ w964983 → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : w091487, z s ≠ z s') → (∃ s s' : w091487, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![w211692.w478872 (z s), w211692.w478872 (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, w528275 N (w211692.w478872 (z s)) (w211692.w478872 (w s))

def w074002 : Prop :=
  ∀ (w450000 : Type) [Field w450000] [Algebra w450000 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent w450000 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → w091487 → ℂ, (∀ i, z i ∈ w964983) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) w450000,
            (∀ s, MvPolynomial.aeval (fun i => w211692.w478872 (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : w091487, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def w574342 : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def w617873 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def w614822 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def w780200 : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), w528275 N (σ x) (σ y) ↔ w528275 N x y) ∧
    ∀ x : ℂ, w974330 (σ x) ↔ w974330 x

def w608633 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := w211692.w497635 {x} r

def w981562 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, w608633 (x m) r ∧ (w : ℕ∞) ≤ w211692.v857391 K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ w528275 N (x m i) (x m k)

def w801694 : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (w981562 K0 x r w → w981562 K0 (fun m i => σ m (x m i)) r w) ∧
      w546887 K0 (fun m i => σ m (x m i)) = w546887 K0 x

def w276988 : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def w921263 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ w687955 q, (w211692.w455328 q : ℕ∞) ≤ w211692.v857391 K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) w340002, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap w340002 ℂ) F ∈ q

def w293061 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ w687955 q,
    (∀ F : MvPolynomial (Fin n) w340002, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap w340002 ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), w528275 N (x i) (x k) → ∀ y ∈ w687955 q, w528275 N (y i) (y k)) ∧
        ∀ r : ℕ, w211692.w497635 (w687955 q) r ↔ w608633 x r

def w811975 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), w528275 N x y → IsAlgebraic (IntermediateField.adjoin w340002 {x}) y

def w650034 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, w211692.w289926 (z t) ∈ w211692.w122918 w413139 ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ w145145 → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def w982839 : Prop :=
  ∀ (n : ℕ) (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ w145145 → i ∈ w145145) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (w421579 : Finset (Fin n → ℂ)),
      (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ w211692.w046545 w413139 a w145145 g z) →
      c * T ^ ε < (w421579.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          w650034 w413139 a w145145 g z ∧ z 0 ∈ w421579

def w868891 : Prop := w211692.w147117 → w982839

def w847755 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), w981562 K0 x r w →
    (n : ℕ∞) + w ≤ r + w981450 K0 (Set.range (w141639 x))

def w470925 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), w981562 K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + w981450 K0 (Set.range (w141639 x))

def w811879 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B → w982839 → ∀ n : ℕ, w847755 n

def v088177 {n : ℕ} (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ w145145 ↔ w974330 (y i)) ∧ (∀ i ∈ w145145, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ w145145 → a i ∈ T ∧ a i ∉ w145145 ∧ ∃ N : ℕ, w528275 N (y (a i)) (y i)

open Classical in
def w754429 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (w413139 : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  w413139.image (MvPolynomial.map (algebraMap K0 ℂ))

def v575289 : Prop := ∀ n : ℕ, w470925 n → w847755 n

def v952115 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B → w982839 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      w981562 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
          (w413139 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ w981562 K0 x' r 0 ∧
          w981450 K0 (Set.range (w141639 x')) = w981450 K0 (Set.range (w141639 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ w546887 K0 x' ↔ F ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, v088177 T w145145 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = x' m

def w283116 (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ w974330 x → w528275 N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → w974330 x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ w528275 N x x

def w326272 : Prop :=
  ∀ c κ : ℝ, w283116 c κ → w982839 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      w981562 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
          (w413139 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ w981562 K0 x' r 0 ∧
          w981450 K0 (Set.range (w141639 x')) = w981450 K0 (Set.range (w141639 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ w546887 K0 x' ↔ F ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, v088177 T w145145 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = x' m

def w472426 : Prop := w099071.w174256 → w326272 → v952115

theorem w836807 : w472426 := by
  intro w820497 w389072 A B hA hU w755951
  obtain ⟨κ, hκ, w332812⟩ := w820497 B
  obtain ⟨c, hc, w817660⟩ := w332812 A hA hU
  exact w389072 c κ ⟨hκ, hc, w817660⟩ w755951

def w725293 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (w790841 : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ w790841 '' (J : Set (Fin n)))

open Classical in
def w437549 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
    (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (w790841 : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t k))) ∧ w528275 N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, w528275 N (w211692.w478872 (z t i)) (w211692.w478872 (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ w145145).image a).card ≤ I.card + T.card ∧
    x0 ∈ w211692.w122918 w413139 ∧ (∀ i ∈ J, x0 i = w790841 i) ∧
    AlgebraicIndependent (w725293 K0 w790841 J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (w725293 K0 w790841 J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (w725293 K0 w790841 J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval w790841 F = 0

def w513889 : Prop :=
  w211692.w578116 → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (w413139 : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (w790841 : Fin n → ℂ),
      v088177 T w145145 a w790841 → w650034 w413139 a w145145 g z → w211692.w289926 (z 0) = w790841 → w437549 K0 T w145145 a w413139 z w790841

def w961996 : Prop :=
  w211692.w578116 → ∀ n : ℕ, (∀ n' < n, w847755 n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), w981562 K0 x r 0 →
      ∀ (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (w413139 : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ w546887 K0 x ↔ F ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, v088177 T w145145 a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = x m ∧ w437549 K0 T w145145 a (w754429 w413139) z (x m)) →
          (n : ℕ∞) ≤ r + w981450 K0 (Set.range (w141639 x))

def w923414 : Prop := w211692.w578116 → v575289 → v952115 → w513889 → w961996 → w811879

def w419732 {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, w974330 c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, w528275 N (x a) (x i)

def w507715 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  w419732 (w687955 p) T' ∧ T'.card = sInf {r : ℕ | w211692.w497635 (w687955 p) r}

def w810207 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), w507715 p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ w687955 p, w099071.v667774 N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → w211692.w316019 q < w211692.w316019 p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ w687955 q, w099071.v667774 N y i k

def w254642 : Prop := (∀ n : ℕ, w847755 n) → w810207

def w930720 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w211692.w316019 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → w211692.w316019 q < e →
          ∃ q' ∈ Qs, q' ≤ q

def w051106 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        w211692.w316019 q < w211692.w316019 q'}.Finite

def w130405 : Prop := w810207 → w930720

def w306342 : Prop := w930720 → w051106

def w434440 : Prop := w211692.w413159 → w211692.w925767

def w355976 : Prop :=
  w211692.w147117 → w211692.w578116 → w868891 → v575289 → v952115 → w513889 → w961996 → w254642 → w130405 → w211692.w413159

def w283421 : Prop :=
  w211692.w147117 → w211692.w578116 → w868891 → v575289 → v952115 → w513889 → w961996 → w254642 → w130405 → w306342 → w211692.w797695

def w995057 : Prop :=
  w211692.w147117 → w211692.w578116 → w868891 → v575289 → v952115 → w513889 → w961996 → w254642 → w130405 → w434440 → w211692.w925767

theorem w493821 : w211692.w413159 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B → w930720 := Iff.rfl

theorem w022143 : w211692.w797695 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B → w051106 := Iff.rfl

theorem w653893 : w885501 := fun _ _ _ _ f => (w812202 f).injective

theorem w440807 {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, w974330 (y i)) :
    v088177 ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end w211692.Z
