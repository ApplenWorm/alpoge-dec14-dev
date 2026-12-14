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

def w486073 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, v747052.Sub.v345744 (fun k => t k i) ((x i).step (α i))

theorem w423369 {N' : w322504.{0} K} (φ : N.tov747052.Hom N'.tov747052)
    (h : ∀ A : N.Sub Unit, w553964 (M := N') (φ.app Unit A) = w553964 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (w486073 t x α) = w486073 t (fun i => w842033 φ h (x i)) α := by
  simp only [w486073, w322504.w315712, v747052.Hom.w294839, w322504.w829031]
def w736978 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    w553964 (w486073 t (fun i => x (σ g (a i))) α) = w553964 (w486073 t (fun i => x (a i)) α)

private theorem w985290 {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, w560912.w767154]
  | some q => rfl

theorem w541087 {x : T → N.F} {σ : Γ → T → T} (inv : w736978 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.w056596 (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.tov747052.Hom N.tov747052, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), w553964 (M := N) (ψ.app ι A) = w553964 A := by
  refine (w322504.v134199 N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (w322504.w056596.mono
      (Set.range_subset_iff.2 fun q => w322504.w684433 (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [w985290 ho, w985290 (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem w816513 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : w736978 x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : w322504.{0} K) (φ : M₀.tov747052.Hom N.tov747052)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), w553964 (M := N) (φ.app ι S) = w553964 S)
      (a : w696799 Γ M₀) (x₀ : T → M₀.F),
      M₀.v296260 = N.v296260 ∧ (∀ τ, w842033 φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.w392085 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (w842033 (N.w831806 𝒰) (w602670 Unit)) := fun τ => by
    rw [w322504.w925450]
    exact fun α => w322504.w684433 (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : w736978 x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← w602670 κ, ← w602670 κ,
      w423369 _ (w602670 Unit), w423369 _ (w602670 Unit)]
    simpa only [hx₀] using inv g t b α
  have w702419 : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).w056596 (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    w322504.w407930 (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (w560912.step · q.2) (hx₀ q.1)⟩)
  have w645331 : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (w322504.w483992 _ _).injective (by rw [hx₀, ho, w322504.w608777])
  have w868186 : x₀ o = 0 := by simpa only [one] using w645331 1
  choose ψ hψ w990904 using fun g => w541087 inv₀ w868186 w645331 w702419 g
  have w313712 : ψ 1 = v747052.Hom.v011996 _ := w322504.w405055 w702419 (w990904 1) (w322504.w289513.v011996 _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, v747052.Hom.v785965])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    w322504.w405055 w702419 (w990904 _) (w322504.w289513.comp (w990904 h) (w990904 g))
      (Set.forall_mem_range.2 fun q => by simp only [v747052.Hom.v179357, hψ, mul])
  exact ⟨N.gen 𝒰, N.w831806 𝒰, w602670,
    ⟨⟨ψ, fun _ _ _ => by rw [w313712, v747052.Hom.v785965], fun _ _ _ _ _ => by rw [hmul, v747052.Hom.v179357]⟩,
      w990904⟩, x₀, w602670.v296260.symm, hx₀,
    fun g τ => w560912.ext (funext fun α => hψ g τ α)⟩
end w696799

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := v954643 p ⊕ {φ : w042895 p // w736061 p φ}

theorem w650857 (g : w921064 p) {φ : w042895 p} (h : w736061 p φ) :
    w736061 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem w421896 {c : ZMod p} (hc : c ≠ 0) {φ : w042895 p} :
    w736061 p (c • φ) ↔ w736061 p φ := by
  simp [w736061, hc]
theorem w689043 (i : ℕ) : w736061 p (w864331 p i) := by
  refine ⟨fun h => by simpa [w864331, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [w864331, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem w296495 : w736061 p (w864331 p 0 + w864331 p 1) := by
  refine ⟨fun h => by simpa [w864331, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [w864331, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : w921064 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, w650857 g φ.2⟩

private theorem w194015 (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : w921064 p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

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
theorem w559904.w875087 {N : w322504.{0} (w702044 p)} (hN : N.v296260 = 1) {F : v954643 p → N.F}
    {H : w042895 p → N.F} (h : w559904 F H) :
    ∃ Z : w052702 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, w736061 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @w816513 (w702044 p) _ N (w921064 p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      w194015 move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.w646749]
  have inj := (w322504.w483992 j (hj Unit)).injective
  have I : ∀ τ τ', w530770 (x₀ τ) (x₀ τ') =
      w530770 (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← w322504.w314965 j (hj Unit), hx, hx]
  let X : v287062 a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : w736061 p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      w062493 := fun g d _ => ha g (.inl d)
      w985462 := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (w650857 g hψ)]; exact ha g _
      w306921 := fun c d hc => inj (by rw [hx, hx]; exact h.w306921 c d hc)
      w524043 := fun c ψ hc => by
        by_cases hψ : w736061 p ψ
        · simp only [dif_pos hψ, dif_pos ((w421896 hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.w524043 c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (w421896 hc).1 hψ)]
      mean := by rw [← w322504.w028751 j (hj Unit), hx]; exact h.mean
      w224517 := by
        simp only [dif_pos (w689043 0)]
        rw [← w322504.w699730 j (hj Unit), hx, hx]; exact h.w224517
      w365569 := (I _ _).trans h.w365569
      w748445 := by simp only [dif_pos (w689043 1)]; exact (I _ _).trans h.w748445
      w332361 := by
        simp only [dif_pos (w689043 0), dif_pos (w689043 1)]
        exact (I _ _).trans h.w332361
      w357752 := inj (by simp only [w322504.w127528, hx]; exact h.w357752)
      w958428 := by
        simp only [dif_pos w296495, dif_pos (w689043 0), dif_pos (w689043 1)]
        exact inj (by simp only [w322504.w127528, hx]; exact h.w958428) }
  have hm₀ : M₀.v296260 = 1 := hm.trans hN
  obtain ⟨B⟩ := w080701.w875087 hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (w052702.w029412 _ hd).trans (hx (.inl d)),
    fun ψ hψ => (w052702.w000454 _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end w357961.w080701.w855494
