module

public import P.M13756
public import P.M69934

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w855494
open w903466 v767560 w322504

section w696799
variable {K : Type} [Field K] {N : w322504.{0} K} {Γ T : Type}

def w486073 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, v747052.Sub.v345744 (fun k => t k i) ((x i).step (α i))

theorem w423369 {N' : w322504.{0} K} (φ : N.tov747052.Hom N'.tov747052)
    (h : ∀ A : N.Sub Unit, w553964 (M := N') (φ.app Unit A) = w553964 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (w486073 t x α) = w486073 t (fun i => w842033 φ h (x i)) α := by
  simp only [w486073, w315712, φ.w294839, w829031]

def w736978 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    w553964 (w486073 t (fun i => x (σ g (a i))) α) = w553964 (w486073 t (fun i => x (a i)) α)

theorem w541087 {x : T → N.F} {σ : Γ → T → T} (inv : w736978 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.w056596 (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.tov747052.Hom N.tov747052, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), w553964 (M := N) (ψ.app ι A) = w553964 A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := v134199 N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, w560912.w767154]) (by simp [r, hσ, w560912.w767154]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem w816513 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : w736978 x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : w322504.{0} K) (φ : M₀.tov747052.Hom N.tov747052)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), w553964 (M := N) (φ.app ι S) = w553964 S) (a : w696799 Γ M₀) (x₀ : T → M₀.F),
      M₀.v296260 = N.v296260 ∧ (∀ τ, w842033 φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.w392085 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.w568828 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => w156381 (N.w831806 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.w192982 𝒰).2 (N.w274566 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).w056596 (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => w407930 <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← w829031 _ (hφ Unit), hx₀]⟩
  have inv₀ : w736978 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, w423369 _ (hφ Unit), w423369 _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (w483992 _ (hφ Unit)).injective (by rw [hx₀, ho, w322504.w608777])
  choose ψ hψ hlg using w541087 inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.w831806 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => w560912.ext (funext (hψ g τ))⟩
  · refine w108536 (ψ 1) (ψ := .v011996 _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, v747052.Hom.v785965]
  · refine w108536 (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [v747052.Hom.v179357, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [v747052.Hom.v179357, hψ, hψ, hψ, mul]
end w696799

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := v954643 p ⊕ {φ : w042895 p // w736061 p φ}

theorem w650857 (g : w921064 p) {φ : w042895 p} (h : w736061 p φ) : w736061 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem w421896 {c : ZMod p} (hc : c ≠ 0) {φ : w042895 p} : w736061 p (c • φ) ↔ w736061 p φ := by
  simp only [w736061, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem w689043 (i : ℕ) : w736061 p (w864331 p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [w864331, e] using LinearMap.congr_fun h (e p i)
  · simp [w864331, e, hn.ne]
theorem w296495 : w736061 p (w864331 p 0 + w864331 p 1) := by
  refine ⟨fun h => ?_, ((w689043 (p := p) 0).2.and (w689043 (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [w864331, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : w921064 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, w650857 g φ.2⟩

structure w559904 {N : w322504.{0} (w702044 p)} (F : v954643 p → N.F) (H : w042895 p → N.F) : Prop where
  w646749 : F 0 = 0
  inv : w736978 (Sum.elim F fun φ => H φ.1) Tag.move
  w306921 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  w524043 : ∀ (c : ZMod p) φ, c ≠ 0 → w736061 p φ → H (c • φ) = H φ
  mean : (F (e p 0)).v463997 = 0
  w224517 : w560912.w880964 (F (e p 0)) (H (w864331 p 0))
  w365569 : w530770 (F (e p 0)) (F (e p 1)) = 0
  w748445 : w530770 (F (e p 0)) (H (w864331 p 1)) = 0
  w332361 : w530770 (H (w864331 p 0)) (H (w864331 p 1)) = 0
  w357752 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  w958428 : H (w864331 p 0 + w864331 p 1) ⊞₂ H (w864331 p 1) = H (w864331 p 0) ⊞₂ H (w864331 p 1)

open Classical in
theorem w559904.w875087 {N : w322504.{0} (w702044 p)} (hN : N.v296260 = 1) {F : v954643 p → N.F} {H : w042895 p → N.F}
    (h : w559904 F H) : ∃ Z : w052702 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, w736061 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := w816513 (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.w646749
  let H₀ : w042895 p → M₀.F := fun φ => if hφ : w736061 p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have w813106 : ∀ {φ} (hφ : w736061 p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, w842033 ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, w736061 p φ → w842033 ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [w813106 hφ, hx]; rfl
  have inj := (w483992 ι (hι Unit)).injective
  have e₀ := w689043 (p := p) 0
  have e₁ := w689043 (p := p) 1
  let X : v287062 a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      w062493 := fun g d _ => move g _
      w985462 := fun g φ hφ => by rw [w813106 hφ, w813106 (w650857 g hφ), move]; rfl
      w306921 := fun c d hc => inj (by rw [hF, hF, h.w306921 c d hc])
      w524043 := fun c φ hc => by
        by_cases hφ : w736061 p φ
        · exact inj (by rw [hH hφ, hH ((w421896 hc).2 hφ), h.w524043 c φ hc hφ])
        · simp only [H₀, w421896 hc, hφ, dite_false]
      mean := by rw [← w322504.w028751 ι (hι Unit), hF, h.mean]
      w224517 := by rw [← w699730 ι (hι Unit), hF, hH e₀]; exact h.w224517
      w365569 := by rw [← w322504.w314965 ι (hι Unit), hF, hF, h.w365569]
      w748445 := by rw [← w322504.w314965 ι (hι Unit), hF, hH e₁, h.w748445]
      w332361 := by rw [← w322504.w314965 ι (hι Unit), hH e₀, hH e₁, h.w332361]
      w357752 := inj (by simp only [w322504.w127528, hF, h.w357752])
      w958428 := inj (by simp only [w322504.w127528, hH e₀, hH e₁, hH w296495, h.w958428]) }
  obtain ⟨B⟩ := w357961.w080701.w875087 (mass.trans hN) X
  let Z : w052702 p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.w029412 hd).trans (hF d), fun φ hφ => (Z.w000454 hφ).trans (hH hφ)⟩

end w357961.w080701.w855494
