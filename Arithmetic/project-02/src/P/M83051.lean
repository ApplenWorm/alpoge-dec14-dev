import P.M50120

namespace w439130.w902588

open scoped Classical

noncomputable def w838224 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    v211053 k F :=
  v211053.v588356 fun P : w877358 k F => max 0 (-(P.v121985 x))

noncomputable def w165370 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (w877358 k F → F) :=
  Submodule.span k {α | {P : w877358 k F | ¬ P.v494659 0 (α P)}.Finite}

noncomputable def w119155 {k F : Type} [Field k] [Field F] [Algebra k F] (E : v211053 k F) :
    Submodule k (w877358 k F → F) :=
  Submodule.span k {α | ∀ P : w877358 k F, P.v494659 (-(E P)) (α P)}

noncomputable def v930599 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (w877358 k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : w877358 k F => (LinearMap.id : F →ₗ[k] F))

abbrev w377109 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : v211053 k F) : Type :=
  ↥(w165370 k F) ⧸ Submodule.comap (w165370 k F).subtype (w119155 E ⊔ v930599 k F)

noncomputable def w249839 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : v211053 k F) : ℕ :=
  Module.finrank k (w377109 k E)

def w396093 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def w938062 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : w396093 φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def w126199 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  w938062 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def w470032 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def w480225 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F),
  IsDiscreteValuationRing P.R

def w675854 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : w877358 k F, 0 < P.v121985 x

def w186089 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (P Q : w877358 k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.v121985 z ∧ Q.v121985 z ≤ 0

def w676008 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (S : Finset (w877358 k F)) (P : w877358 k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.v121985 u ∧ ∀ Q ∈ S, Q ≠ P → Q.v121985 u < 0

def w889099 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (x : F)
  (S : Finset (w877358 k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.v121985 x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def w377650 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (A B : v211053 k F), A ≤ B →
    (Module.finrank k (w169090 k B) : ℤ) ≤ Module.finrank k (w169090 k A) + (B - A).v957260

def w960123 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (w169090 k ((r : ℤ) • w838224 k x))

def w887102 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F],
  ∃ γ : ℤ, ∀ E : v211053 k F, E.v957260 + 1 - γ ≤ Module.finrank k (w169090 k E)

def w214707 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (A B : v211053 k F), A ≤ B → FiniteDimensional k (w377109 k A) →
    FiniteDimensional k (w377109 k B) ∧ (w249839 k A : ℤ) - w249839 k B =
      (B - A).v957260 - ((Module.finrank k (w169090 k B) : ℤ) - Module.finrank k (w169090 k A))

def w099021 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F],
  ∃ γ : ℤ, ∀ E : v211053 k F, FiniteDimensional k (w377109 k E) ∧
    (Module.finrank k (w169090 k E) : ℤ) - w249839 k E = E.v957260 + 1 - γ

def w053406 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (lam mu : (w877358 k F → F) →ₗ[k] k) (E E' : v211053 k F),
    (∀ α ∈ w119155 E ⊔ v930599 k F, lam α = 0) → (∀ α ∈ w119155 E' ⊔ v930599 k F, mu α = 0) →
    (∃ α ∈ w165370 k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ w165370 k F, mu α = lam (fun P => f * α P)

def w551222 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (Φ : Frame k F),
  ∃ lam : (w877358 k F → F) →ₗ[k] k,
    (∀ α ∈ w165370 k F, ∀ S : Finset (w877358 k F), (∀ P ∉ S, P.v494659 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.v163401 P (α P)) ∧ ∀ α ∈ v930599 k F, lam α = 0

def w482261 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (E : v211053 k F), w249839 k E = Module.finrank k (w169090 k (Φ.K - E))

def w245698 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F), Module.finrank k (w139783 k F) = Module.finrank k (w169090 k Φ.K)

def w281008 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (Φ : Frame k F),
  (Function.support fun P : w877358 k F => -(P.v121985 (Φ.D P.v901826))).Finite

def w245898 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.v494659 0 f → P.v494659 (-c) (a f)

def w629827 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], w030724 k (RatFunc k)

def w264581 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → w396093 φ ∧ w938062 φ = LinearMap.trace k W (φ.restrict h)

def w811345 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    w396093 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ w126199 π f g = 0

def w760565 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    w396093 (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    w126199 π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.v163401 P (f * Φ.D g)

def w661155 : Prop := w470032

def w283111 : Prop := w028019

def w932098 : Prop := w796879

def w861474 : Prop := w629827

def w952222 : Prop := w470032 → w480225

def w830278 : Prop := w480225 → w458836 ∧ w290944 ∧ w620385 ∧ w420554 ∧ w478370

def w544702 : Prop := w480225 → w470032 → w458836 → w290944 → w620385 → w420554 → w424825

def w232000 : Prop := w480225 → w470032 → w458836 → w420554 → w675854

def w682734 : Prop := w675854 → w458836 → w290944 → w620385 → w420554 → w419132

def w676170 : Prop := w480225 → w458836 → w420554 → w186089

def w769398 : Prop := w186089 → w458836 → w290944 → w620385 → w420554 → w676008

def w182530 : Prop := w676008 → w458836 → w290944 → w620385 → w420554 → w478370 → w014210

def w896512 : Prop := w014210 → w470032 → w458836 → w290944 → w620385 → w420554 → w478370 → w424825 →
  w889099

def w186372 : Prop := w889099 → w458836 → w620385 → w660009

def w671182 : Prop := w675854 → w458836 → w290944 → w620385 → w420554 → w666434

def w673927 : Prop := w458836 → w290944 → w620385 → w312677

def w511576 : Prop := w312677 → w458836 → w290944 → w620385 → w420554 → w478370 → w424825 → w666434 →
  w246001 ∧ w377650

def w753123 : Prop := w470032 → w312677 → w246001 → w377650 → w458836 → w290944 → w620385 → w420554 → w660009 →
  w014210 → w960123

def w105780 : Prop := w960123 → w889099 → w246001 → w377650 → w470032 → w660009 → w458836 → w653838

def w906768 : Prop := w653838 → w660009 → w458836 → w290944 → w620385 → w420554 → w465028

def w218570 : Prop := w960123 → w653838 → w465028 → w246001 → w377650 → w312677 → w660009 → w458836 → w290944 →
  w620385 → w420554 → w014210 → w887102

def w807335 : Prop := w014210 → w246001 → w377650 → w312677 → w458836 → w290944 → w620385 → w420554 →
  w478370 → w424825 → w214707

def w824828 : Prop := w214707 → w887102 → w246001 → w377650 → w465028 → w312677 → w014210 → w458836 → w290944 →
  w620385 → w420554 → w424825 → w478370 → w099021

def w677489 : Prop := w099021 → w246001 → w377650 → w312677 → w465028 → w660009 → w458836 → w290944 → w620385 →
  w420554 → w053406

def w357586 : Prop := w458836 → w290944 → w620385 → w420554 → w424825 → w478370 → w402676 ∧ w573024

def w904052 : Prop := w402676 → w573024 → w458836 → w290944 → w620385 → w420554 → w424825 → w503973

def w827247 : Prop := w480225 → w186089 → w675854 → w458836 → w290944 → w620385 → w420554 → w470032 → w619956

def w845505 : Prop := w470032 → w028019 → w796879 → w540610

def w929522 : Prop := w470032 → w028019 → w259040

def w184293 : Prop := w619956 → w470032 → w540610 → w458836 → w290944 → w620385 → w420554 → w424825 →
  w186089 → w245898

def w257835 : Prop := w245898 → w402676 → w573024 → w503973 → w540610 → w259040 → w458836 →
  w290944 → w620385 → w420554 → w424825 → w491458

def w943704 : Prop := w660009 → w653838 → w491458 → w503973 → w259040 → w458836 → w290944 → w620385 → w420554 →
  w478370 → w281008

def w179398 : Prop := w491458 → w503973 → w259040 → w458836 → w478370 → w281008 → w540610 → w290944 →
  w620385 → w420554 → w742985

def w527882 : Prop := w503973 → w573024 → w402676 → w491458 → w259040 → w540610 → w458836 →
  w290944 → w620385 → w420554 → w424825 → w054896

def w765136 : Prop := w259040 → w457985

def w880170 : Prop := w503973 → w402676 → w573024 → w054896 → w742985 → w458836 → w290944 → w620385 →
  w420554 → w424825 → w478370 → w714992 ∧ w606801 ∧ w185374

def w995945 : Prop := w503973 → w402676 → w491458 → w054896 → w259040 → w458836 → w478370 → w290944 →
  w620385 → w420554 → w542194

def w036531 : Prop := w264581

def w509810 : Prop := w264581 → w811345

def w371850 : Prop := w264581 → w503973 → w402676 → w573024 → w491458 → w259040 → w458836 →
  w290944 → w620385 → w420554 → w424825 → w478370 → w760565

def w553109 : Prop := w811345 → w760565 → w264581 → w099021 → w666434 → w312677 → w246001 → w458836 →
  w290944 → w620385 → w420554 → w478370 → w014210 → w457985 → w099935

def w583906 : Prop := w099935 → w714992 → w606801 → w281008 → w742985 → w458836 → w290944 → w620385 → w420554 →
  w551222

def w579439 : Prop := w053406 → w551222 → w099021 → w714992 → w606801 → w185374 → w742985 → w312677 →
  w014210 → w402676 → w458836 → w290944 → w620385 → w420554 → w478370 → w424825 → v610620

def w099065 : Prop := v610620 → w099021 → w551222 → w312677 → w246001 → w714992 → w606801 → w185374 → w742985 →
  w014210 → w458836 → w290944 → w620385 → w420554 → w478370 → w482261

def w303699 : Prop := w540610 → w259040 → w742985 → w312677 → w281008 → w491458 → w458836 → w290944 →
  w620385 → w420554 → w478370 → w245698

def w736488 : Prop := w099021 → w482261 → w245698 → w666434 → w312677 → w246001 → w620385 →
  w870793

def w578496 : Prop := w870793 → w666434 → w312677 → w246001 → w620385 → w407845

def w180190 : Prop := w465028 → w660009 → w312677 → w458836 → w899874

def w498545 : Prop := w870793 → w407845 → w899874 → w246001 → w377650 → w312677 → w465028 → w660009 → w458836 →
  w540610 → w419132 → w536477 ∧ w754131 ∧ w706874

def w773966 : Prop := w870793 → w536477 → w014210 → w312677 → w899874 → w458836 → w290944 → w620385 →
  w420554 → w540610 → w056772

def w886876 : Prop := w870793 → w407845 → w536477 → w653838 → w312677 → w465028 → w660009 → w458836 → w540610 →
  w290944 → w620385 → w420554 → w387572

def w475472 : Prop := w312677 → w458836 → w290944 → w620385 → w420554 → w544233

def w963365 : Prop := w544233 → w870793 → w536477 → w899874 → w312677 → w246001 → w458836 → w540610 →
  w128487

def w521499 : Prop := w629827 → w480225 → w458836 → w290944 → w620385 → w420554 → w731014

def w120990 : Prop := w629827 → w731014 → w407845 → w742985 → w458836 → w290944 → w620385 → w420554 → w478370 →
  w540610 → w489125

def w815023 : Prop := w470032 → w319716

def w324533 : Prop := w470032 → w995632

def w183242 : Prop := w458836 → w290944 → w620385 → w420554 → w478370 → w898008

def w796418 : Prop := w898008 → w653838 → w056772 → w660009 → w666434 → w675854 → w458836 → w290944 →
  w620385 → w420554 → w971805

def w243677 : Prop := w898008 → w971805 → w312677 → w458836 → w290944 → w620385 → w420554 → w478370 → w820609

def w783817 : Prop := w971805 → w898008 → w619956 → w458836 → w290944 → w620385 → w420554 → w478370 → w424825 →
  w014210 → w294393

def w786684 : Prop := w971805 → w898008 → w294393 → w619956 → w424825 → w458836 → w290944 → w620385 → w420554 →
  w014210 → w082313

def w711883 : Prop := w971805 → w898008 → w407845 → w742985 → w540610 → w028019 → w281008 → w491458 →
  w503973 → w458836 → w290944 → w620385 → w420554 → w478370 → w660009 → w970130

def w144195 : Prop := w971805 → w898008 → w014210 → w387124 → w294393 → w458836 → w290944 → w620385 →
  w420554 → w012624

def w834084 : Prop := w012624 → w971805 → w898008 → w387124 → w503973 → w573024 → w402676 →
  w458836 → w290944 → w620385 → w420554 → w424825 → v891957

def w203066 : Prop := w870793 → w407845 → w536477 → w754131 → w995632 → w971805 → w898008 → w970130 →
  w653838 → w312677 → w660009 → w458836 → w290944 → w620385 → w420554 → w530961

def w276250 : Prop := w470032 → w921352

def w793599 : Prop := w470032 → w497578

def w923308 : Prop := w480225 → w458836 → w290944 → w620385 → w420554 → w478370 → w619956 → w675854 →
  w898008 → w287096

def w213676 : Prop := w028019 → w796879 → w980246

def w539264 : Prop := w287096 → w312677 → w246001 → w870793 → w407845 → w536477 → w377650 →
  w540610 → w633154

def w703309 : Prop := w633154 → w980246 → w287096 → w742985 → w870793 → w281008 →
  w540610 → w663416

def w046363 : Prop := w458836 → w290944 → w620385 → w420554 → w387124

def w296831 : Prop := w387124 → w470032 → w822599

end w439130.w902588
