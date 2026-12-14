import P.M88429

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def w787180 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), w338792 L b → w184750 L b

def w069303 : Prop := w787180

def w591194 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (w549286 b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - w220534 Ω l) < 1)) ∧
  (w549286 b w z → w z = 1 ∧ w549286 b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → w549286 b w (algebraMap Ω F u * z + algebraMap Ω F e))

def w183397 : Prop := w591194

def w133420 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), w549286 b w z →
  (∀ p, w (aeval z p) = w902116 b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), w902116 b q = 1 ∧
    ∀ j, w (r j) = w902116 b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def w909309 : Prop := w787180 → w133420

def w204214 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, w549286 b w (AdjoinSimple.gen Ω z)

def w336757 : Prop := w787180 → w204214

def w682758 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def w375385 : Prop := w682758

def w088006 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), w024565 b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → w024565 b w

def w197983 : Prop := w088006

def w168961 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), w549286 b w z → w024565 b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', w549286 b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → w024565 b w)

def w352152 : Prop := w787180 → w133420 → w088006 → w168961

def v090508 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, w024565 b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def w622455 : Prop := w787180 → v090508

def w878899 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), w024565 b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def w986634 : Prop := w682758 → w088006 → v090508 → w878899

def w583696 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ v954533 b v z

def w413749 : Prop := w204214 → w682758 → w168961 → w878899 → w583696

def w507421 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, w549286 b (v i) (z i)) →
    ∃ (S : w753444 L) (V : w815563 F S) (e : S.ι ≃ ι), w398337 b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def w265860 : Prop := w325526 → w787180 → w591194 → w133420 → w507421

def w691455 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, w024565 b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def w884441 : Prop := v090508 → w691455

def w566273 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, w024565 b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    v885827 w₀ (w223440 v) (⊤ : Submodule K F)

def w694358 : Prop := w691455 → w566273

def w986834 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), w024565 b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → v885827 w₀ (w223440 v) (⊤ : Submodule K F)

def w142451 : Prop := w900823 → w682758 → w088006 → w878899 → w566273 → w986834

def w520578 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → v954533 b v z → v885827 ((v i).comap (algebraMap Ω⟮z⟯ F)) (w223440 v) (⊤ : Submodule Ω⟮z⟯ F)

def w594315 : Prop := w168961 → w986834 → w520578

def w743118 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → v954533 b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → v885827 b (w223440 v) W

def w056471 : Prop := w900823 → w787180 → w133420 → w520578 → w743118

def w811214 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), v954533 b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def w476387 : Prop := w133420 → w520578 → w168961 → w811214

def w388826 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → v954533 b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def w932449 : Prop := w133420 → w811214 → w168961 → w388826

def w926448 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), w549286 b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def w091790 : Prop := w787180 → w133420 → w926448

def w132905 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), w549286 b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def w604894 : Prop := w133420 → w168961 → v090508 → w583696 → w520578 → w388826 → w926448 → w132905

def v992012 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (w : Valuation F ℝ≥0) (z : F), w549286 b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def w959243 : Prop := w325526 → w591194 → w132905 → v992012

def w629063 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (w : Valuation F ℝ≥0) (z : F), w549286 b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → v885827 b w W

def w262456 : Prop := w325526 → w591194 → w133420 → w168961 → v090508 → w583696 → w743118 → v992012 →
  w629063

def w559294 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ b : w267866 L t, w338792 L b.1

def w286592 : Prop := w900823 → w559294

def w742858 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  V.w032377 b

def w035091 : Prop := w325526 → w787180 → w591194 → w168961 → w742858

def w854030 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  v885827 b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def w923841 : Prop := w900823 → w629063 → w742858 → w854030

def w671682 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, w902116 b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def w554834 : Prop := w325526 → w787180 → w591194 → w133420 → w811214 → w671682

def w698833 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.w799124 f β → V.w799124 a β) ∧ (∀ x : w877358 Ω F, x.v494659 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - w220534 Ω l) < 1 → ∃ l' : L, w (a - w220534 Ω l') < 1

def w192069 : Prop := w325526 → w787180 → w742858 → w671682 → w698833

def w361255 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f → V.w549041 b f

def w615826 : Prop := w325526 → w787180 → w591194 → w742858 → w698833 → w361255

def w007915 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def w477713 : Prop := w007915

def v250624 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def w630729 : Prop := w007915 → v250624

def w761878 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), w902116 b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, w902116 b (p k j) ≤ w223440 V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def w398987 : Prop := w325526 → w787180 → w591194 → w133420 → v090508 → w520578 → w742858 → w761878

def w339081 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, v954533 b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), w781595 b p p' ∧ w781595 b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def w946825 : Prop := w787180 → w133420 → w742858 → v250624 → w761878 → w339081

def w287593 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : w877358 k F) (_ : x.v494659 0 f ∧ x.val f = c), x.v121985 a = p.rootMultiplicity c - q.rootMultiplicity c

def w221010 : Prop := w325526 → w287593

def w108652 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), w338792 L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), w781595 b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def w484837 : Prop := w787180 → w108652

def w233111 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), v954533 b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : w877358 Ω F) (_ : x.v494659 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.v121985 a =
    ∑ᶠ (β : S.w931005) (_ : V.w799124 f β ∧ V.ev β f = l), β.2.v121985 (V.red β.1 a)

def w287384 : Prop := w325526 → w787180 → w591194 → w742858 → w339081 → w287593 → w108652 → w233111

def w194210 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f →
  (v964276 Ω f).w438562 = ∑ i, (v964276 L (V.red i f)).w438562

def w753412 : Prop := w325526 → w591194 → w742858 → w233111 → w194210

end w439130.w902588.w984841
