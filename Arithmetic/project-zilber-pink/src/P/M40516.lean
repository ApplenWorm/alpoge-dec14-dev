import P.M51396

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F

noncomputable section

open Filter Topology

def w927159 {w373012 : Type} {ℓ : ℕ} (κ : w373012 → Fin ℓ → ℚ) (β : w373012 →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def w283145 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def w104877 : Prop :=
  ∀ (Λ I w373012 : Type) [Fintype Λ] [Fintype I] [Fintype w373012] (ℓ : ℕ)
    (lt : (w373012 →₀ ℕ) → (w373012 →₀ ℕ) → Prop), IsStrictTotalOrder (w373012 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : w373012 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (w373012 →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ w927159 κ (β i) = w927159 κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (w373012 → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (w373012 →₀ ℕ)))
          (a : (I →₀ ℕ) × (w373012 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (w373012 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (w373012 → ℂ) → ℂ),
          Set.InjOn (w927159 κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (w373012 →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (w373012 → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def w604587 : Prop :=
  ∀ (Λ w373012 I : Type) [Fintype Λ] [Fintype w373012] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def w652590 : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def w717152 : Prop := w283145 ∧ w104877 ∧ w604587 ∧ w652590

def w459733 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : w211555 α) (ι : Type) [Fintype ι]
    (F : ι → w211555 α), w524132 T S → (∀ᶠ m in w947202, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : w211555 α), w538744 S' S ∧ w524132 T S' ∧ w538744 S' (F i)

def w648031 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : w211555 α) (η : ℝ), 0 < η →
    (∀ᶠ m in w947202, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ w511153 : ℕ → Finset (Finset α),
      (∀ᶠ m in w947202, ((w511153 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ w511153 m, x ∈ B) →
      ∃ S' : w211555 α, w538744 S' S ∧ w524132 T S' ∧ ∀ᶠ m in w947202, ∃ B ∈ w511153 m, S' m ⊆ B

theorem w663245 (h : w459733) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ)
    (ι : Type) [Fintype ι] (F : ι → v623521 N ℓ) (hS : w524132 T S)
    (hF : ∀ᶠ m in w947202, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : v623521 N ℓ), w538744 S' S ∧ w524132 T S' ∧ w538744 S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem w872390 (h : w648031) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in w947202, T m ^ η ≤ ((S m).card : ℝ))
    (w511153 : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in w947202, ((w511153 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ w511153 m, x ∈ B) :
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ ∀ᶠ m in w947202, ∃ B ∈ w511153 m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS w511153 hc

def w174299 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ) (Q : π.W N → Prop),
    Base T S → w668408 T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      w662836 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def w812678 : Prop := ∀ (ℓ : ℕ) (w945614 π' π : w478944 ℓ), v162585 w945614 π' → v162585 π' π → v162585 w945614 π

def w941773 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : v623521 N ℓ) (π₁ π₂ : w478944 ℓ),
    ∃ π : w478944 ℓ, v162585 π π₁ ∧ v162585 π π₂ ∧ (w668408 T π₁ S → w668408 T π₂ S → w668408 T π S)

def w486760 : Prop :=
  ∀ (N ℓ : ℕ) (S : v623521 N ℓ) (π' π : w478944 ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    v162585 π' π → w022429 π S Φ f → ∃ Φ' : π'.W N → ℂ, w022429 π' S Φ' f

def w766113 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (s : ℕ) (π' π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    w184553 T S s π A P → v162585 π' π → w668408 T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, w184553 T S s π' A P' ∧ ∀ᶠ m in w947202, w381933 π' P' m = w381933 π P m

def w878739 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : v623521 N ℓ) (π : w478944 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ w947202 (𝓝 0) →
      ∃ π' : w478944 ℓ, v162585 π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (w668408 T π S → w668408 T π' S)

def w037118 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : w478944 ℓ, v162585 π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (w668408 T π S →
          (∀ C : ℝ, w662836 S (fun m x => ∀ i,
            ‖c' m i * w221971 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          w668408 T π' S)

def w487544 : Prop :=
  ∀ (ℓ : ℕ) (π : w478944 ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b w947202 (𝓝 0) →
    ∃ π' : w478944 ℓ, v162585 π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def w478944.w453730 {ℓ : ℕ} (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) : w478944 ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  w427085 := fun m j => div_ne_zero (π.w427085 m j) (hb m j)
  w378891 := w605702

def w647100 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b w947202 (𝓝 0) →
    (∀ᶠ m in w947202, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0),
      v162585 (π.w453730 b hb w605702) π ∧ (w668408 T π S → w668408 T (π.w453730 b hb w605702) S)

def w366484 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    w670009 T S f → w670009 T S g → w670009 T S (fun m x => f m x + g m x)

def w240865 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    w670009 T S f → w670009 T S g → w670009 T S (fun m x => f m x * g m x)

def w328232 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), w670009 T S f → w670009 T S (fun m x => a m * f m x)

def w855648 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → w670009 T S f → ∀ v : X N ℓ, w670009 T S (fun m x => fderiv ℂ (f m) x v)

def w463443 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ S : v623521 N ℓ,
    w670009 T S (fun _ _ => 1) ∧ ∀ i : Fin N, w670009 T S (fun _ x => x.1 i)

def w091650 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : v623521 N ℓ) (f : ℕ → X N ℓ → ℂ),
    w538744 S' S → w670009 T S f → w670009 T S' f

def w896922 : Prop :=
  w717152 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    w524132 T S → Base T S → w184553 T S s π A P → w670009 T S f →
    w662836 S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[w381933 π P m] x, f m y ≠ 0) →
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ (w164883 T S' ∨ v298554 T S' (s + 1))

def w367924 : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) w947202 atTop) ∧
      (∀ᶠ m in w947202, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) w947202 atTop

def w398255 {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ w153461 A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (w626790 N j))) =ᶠ[𝓝 0] fun _ => 0)

def w805531 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), w398255 A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ w153461 A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def w849782 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), w398255 A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ w153461 A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def w902830 : Prop :=
  w717152 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    w524132 T S → Base T S → w184553 T S s π A P → AnalyticAt ℂ Φ 0 → w153461 A s Φ →
    w662836 S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ (w164883 T S' ∨ v298554 T S' (s + 1))

def w038151 : Prop := w367924 → w805531 → w849782 → w902830 → w717152 → w896922

def w390683 {N ℓ s : ℕ} (π : w478944 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def w059238 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (w626790 N k), 0)

abbrev w953077 (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def w838461 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : w953077 N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (w626790 N (s + k)), 0)) (fun k => (0, w626790 ℓ k))

def w447645 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : w953077 N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def w141201 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (w390683 π P m j) y (w059238 A k)).det

def w979870 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : w953077 N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (w838461 A s i) fun k => w059238 A k))
      fun j => fderiv ℂ (w390683 π P m j) y (b.elim (w838461 A s i) fun k => w059238 A k)).det

def w870233 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → w184553 T S s π A P →
    w662836 S (fun m x => w141201 π A P m x ≠ 0 ∧
      ∃ Ψ : (w953077 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ w381933 π P m ∧ w447645 A s (Ψ y) = w447645 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : w953077 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * w141201 π A P m (Ψ y) =
            w979870 π A P h m i (Ψ y))

def w013628 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → w184553 T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : w953077 N s ℓ), w670009 T S (fun m => w979870 π A P (h m) m i)

def w568793 {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def v972529 : Prop :=
  w717152 → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → w184553 T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → w662836 S (w568793 T J) →
      ∃ D : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def w323795 : Prop :=
  w717152 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → w524132 T S → Base T S → w184553 T S N π A P → False

def w649542 : Prop :=
  w717152 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ (S : v623521 N ℓ) (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    w524132 T S → Base T S → w184553 T S N π A P →
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧
      ∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def w845065 : Prop :=
  ∀ (N ℓ a w625884 k : ℕ) (T : ℕ → ℝ), Tendsto T w947202 atTop → ∀ S : v623521 N ℓ, w524132 T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, w670009 T S (f i)) → (∀ i, w662836 S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ), w625884 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → w662836 S (w568793 T J) →
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧
      (w164883 T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = w625884 ∧ ∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       w662836 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ w662836 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def w817985 : Prop :=
  w717152 → w459733 → w648031 → w174299 → w812678 → w941773 → w486760 → w766113 → w878739 → w037118 → w487544 →
    w366484 → w240865 → w328232 → w855648 → w463443 → w091650 → w896922 → w870233 → w013628 → v972529 → w323795 → w649542 → w845065

theorem w718627 : w091650 := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, w408410⟩ := hf
  exact ⟨π, Φ, fun C => w758804 (hA C) hs, hΦ, γ, hγ, w758804 w408410 hs⟩

theorem w681917 : w812678 := by
  intro ℓ w945614 π' π ⟨R₁, hR₁, w694410, h₁⟩ ⟨R₂, hR₂, w244132, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [w694410, w244132], ?_⟩
  · exact AnalyticAt.comp (by rw [w694410]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end w211692.F
