import P.M52583
import P.M15518

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.K
open w581521 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [v405338 K E] {T : w385834 K} {L : w148367 n} {D : w063846}
open w964983 (w379299 w595371)

theorem w867456 [w510360 T] [w439279 T s] [Field E] [w682062 K E] [w219439 s (v811181 K E) i] [w812906 s D.L j] : w673381 T s (fun _ (g : w427199 D.n E) => N.v298013 D g) (max i j + 16) :=
  have h := (inferInstance : w673381 T s (fun _ (g : w427199 D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := v482476 h.c)).up'
instance w673381.v905798 [w510360 T] [w439279 T s] [Field E] [w682062 K E] [w219439 s (v811181 K E) i] [w812906 s D.L j] [v405338 K α] {f : α → w427199 D.n E} [w335949 T s f k] :
    w673381 T s (fun _ a => N.v298013 D (f a)) (max (max i j + 16) k + 2) := w867456.v325187 α f k
variable [w439279 w309952 s] [v405338 ℝ α]
theorem w405568 [w812906 s D.L j] : w673381 w309952 s (fun _ y => y ∈ w715738 D.L) (j + 23) :=
  have h := (inferInstance : w673381 w309952 s (fun _ (y : w295602 D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.w569409 y.1).PosDef) _)
  (h.comp _ _ _ (h' := v482476 h.c)).up'
instance w673381.w715738 [w812906 s D.L j] {f : α → w295602 D.n ℝ} [w335949 w309952 s f i] : w673381 w309952 s (fun _ a => f a ∈ w715738 D.L) (max (j + 23) i + 2) := w405568.v325187 α f i
instance w673381.pp [w812906 s D.L j] {f g : α → w295602 D.n ℝ} [w335949 w309952 s f i] [w335949 w309952 s g k] :
    w673381 w309952 s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (w673381.w618656 (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance w673381.w990904 [w812906 s D.L j] {f : α → w427199 D.n ℂ} {g : α → w295602 D.n ℝ} [w335949 w309952 s f i] [w335949 w309952 s g k] :
    w673381 w309952 s (fun _ a => D.w746031 (f a) (g a)) (max j (max i k) + 30) :=
  (w673381.w618656 (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.v132842 y) * v * D.v132842 y = 0) inferInstance α f g i k).up'
instance w418122.co [w812906 s D.L j] : w418122 w309952 s (fun p : w295602 D.n ℝ × w295602 D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : w523590 w309952 s (fun p : w295602 D.n ℝ × w295602 D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ v337716 p.1))) _).up'⟩
variable [w387423 s D j]
omit [v405338 ℝ α] in
theorem w590631 : w673381 w309952 s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : w673381 w309952 s (fun _ (y : w295602 D.n ℝ) => ∃ b : w295602 D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.w569409 D.y₀ * (1 - ad D.L ℝ b ^ 2) : w427199 D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.v694194 fun _ y => by
      exact (Set.ext_iff.1 (L.w764984 _ D.L _ D.mem).1.image_eq y).symm
instance w673381.v202846 {f : α → w295602 D.n ℝ} [w335949 w309952 s f i] : w673381 w309952 s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := w590631.v325187 α f i
instance w673381.w425014 {f : α → w427199 D.n ℝ} [w335949 w309952 s f i] : w673381 w309952 s (fun _ a => w379299 D (f a)) (max i j + 55) :=
  ((inferInstance : w673381 w309952 s (fun _ (g : w427199 D.n ℝ × Unit) => N.v298013 D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).w618656
    (S := fun _ g _ => w379299 D g) α f (fun _ => ()) i i (v := ⟨⟨(w673381.const (h := ⟨Fintype.card_sum.trans_le
      (w219439.v153197 (w335949.p (T := w309952) (f := f)).g.c).le⟩)).v694194 fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → w295602 D.n ℝ} [u : w335949 w309952 s x k] [v : w335949 w309952 s y l]
instance w673381.w601178 {g : α → w427199 D.n ℂ} [w335949 w309952 s g i] : w673381 w309952 s (fun _ a => N.w165337 D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (w673381.w618656 (S := fun _ g (p : w295602 D.n ℝ × w295602 D.n ℝ) => p.2 ∈ D.X ∧ D.v132842 p.2 *ᵥ (v337716 p.2 - g *ᵥ v337716 p.1) = v337716 p.2 - g *ᵥ v337716 p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance w673381.v159054 {g : α → w295602 D.n ℂ} [w335949 w309952 s g i] : w673381 w309952 s (fun _ a => D.w062698 (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (w673381.w601178 (g := fun a => D.e2 (g a))).up'
end
instance w418122.w825404 : w418122 w309952 s (fun p : w427199 D.n ℂ × w295602 D.n ℝ => D.w825404 p.1 p.2) (j + 70) :=
  ⟨(w523590.comp₂ (g := fun (g : w427199 D.n ℂ) ξ => (D.v132842 D.y₀ * g * D.e2 ξ * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)).det) w523590.w837989 _ Prod.fst
    (fun p : w427199 D.n ℂ × w295602 D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance w418122.w598952 : w418122 w309952 s (D.co D.y₀) (j + 55) := ⟨(w418122.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance w418122.w595371 : w418122 w309952 s (w595371 D) (j + 62) :=
  ⟨(w523590.comp (g := fun ξ : w295602 D.n ℂ => D.e2 (-star ξ)) w418122.v132842.p _ (D.co D.y₀) _ (h' := ⟨w418122.w598952.p⟩)).up'⟩
instance w418122.v376252 : w418122 w309952 s (w964983.v376252 D) (j + 85) :=
  ⟨(w418122.w597550.p.comp _ _ _ (h' := ⟨w418122.w825404.p.comp₂ _ (w964983.w595371 D) (fun y => y) _ _ (u := ⟨w418122.w595371.p⟩)⟩)).up'⟩

example {R : ℕ} (w296653 : w388819) (h : w224615 D R) : w580425 (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * w964983.v376252 D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := w296653.w975141 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  exact w402775 (w975141 h.1) 150

end w399838.K
