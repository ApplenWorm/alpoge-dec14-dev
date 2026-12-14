import Mathlib
import P.M83831
import P.M51396
import P.M40516
import P.M13195
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w026710

noncomputable section

open Filter Topology w211692.F

def w519884 {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure v827334 where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [w265577 : DecidableEq ι]
  L : Type
  w287700 : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  w161820 : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] v827334.fin v827334.w265577

structure v827334.v364617 (M : v827334) : Prop where
  w957325 : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  w779143 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.w287700 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.w161820 m d ζ → M.w161820 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (w519884 d') (M.R l m ζ) = 0) → M.w161820 m d' ζ

def w426494 (M : v827334) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.w287700 m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev w282877 (M : v827334) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def w167928 (M : v827334) (S : v623521 M.K 0) (g : w282877 M) : Prop :=
  w662836 S (fun m x => M.w161820 m (g m x) x.1 ∧ ¬ w426494 M m x.1)

def w484076 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) : Prop :=
  ∀ᶠ m in w947202, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def w933225 {M : v827334} (δ : ℕ) (S : v623521 M.K 0) (g : w282877 M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in w947202, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (w519884 (g m x)) G = 0

def w523437 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, w933225 δ S g J

def w956560 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → w933225 δ S g J

def w735241 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem w911592 {n : ℕ} (j : w211692.GL.w932335 n) (G : MvPolynomial (w211692.GL.w932335 n) ℂ) :
    w211692.GL.w735241 j G = w735241 j G := rfl

def w448496 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (w847787 : Finset M.ι) : Prop :=
  ∀ j, j ∉ w847787 → ∀ᶠ m in w947202, (Pm j m).vars ⊆ insert j w847787 ∧
    ∀ x ∈ S m, MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0

structure v514832 (M : v827334) where
  w417231 : ℕ
  ℓ : ℕ
  w342662 : ℕ
  w173738 : ℕ
  emb : ℕ → X M.K 0 → X w417231 ℓ
  w334975 : ℕ → X w417231 ℓ → M.ι → ℂ
  zeta : ℕ → X w417231 ℓ → Fin M.K → ℂ
  f : Fin w173738 → ℕ → X w417231 ℓ → ℂ
  h : ℕ → X w417231 ℓ →ₗ[ℂ] (Fin w342662 → ℂ)
  eg : M.ι → Fin w417231
  w586492 : ℕ → M.ι → ℤ
  w271790 : Fin ℓ → Fin M.K → ℚ

open Classical in
def v514832.w715144 {M : v827334} (w196953 : v514832 M) (S : v623521 M.K 0) : v623521 w196953.w417231 w196953.ℓ :=
  fun m => (S m).image (w196953.emb m)

open Classical in
def v514832.pull {M : v827334} (w196953 : v514832 M) (S : v623521 M.K 0) (S' : v623521 w196953.w417231 w196953.ℓ) : v623521 M.K 0 :=
  fun m => (S m).filter (fun x => w196953.emb m x ∈ S' m)

structure v514832.Spec {M : v827334} (w196953 : v514832 M) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (w196953.emb m) (S m : Set (X M.K 0))
  base : Base T (w196953.w715144 S)
  w261823 : ∀ i, w670009 T (w196953.w715144 S) (w196953.f i)
  w206765 : ∀ i, w662836 (w196953.w715144 S) (fun m x => w196953.f i m x = 0)
  w674636 : ∀ e, ∃ i, ∀ m x, w196953.f i m x = MvPolynomial.eval (w196953.w334975 m x) (Pm e m)
  w281465 : ∀ m, ∀ x ∈ S m, w196953.w334975 m (w196953.emb m x) = w519884 (g m x)
  w782393 : ∀ m, ∀ x ∈ S m, w196953.zeta m (w196953.emb m x) = x.1
  w298176 : Function.Injective w196953.eg
  w254282 : ∀ m x (e : M.ι), w196953.w334975 m x e = (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (w196953.eg e)
  w232487 : ∃ C : ℝ, ∀ᶠ m in w947202, ∃ (w065344 : Fin M.K → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, w196953.zeta m x = w065344 + w061356 x) ∧ ∀ x, ‖w061356 x‖ ≤ T m ^ C * ‖x‖
  w689330 : ∀ m x, x.2 = fun i => ∑ j, ((w196953.w271790 i j : ℚ) : ℂ) * w196953.zeta m x j
  w888895 : w196953.ℓ + Module.finrank ℚ Λ = M.K
  w826657 : ∀ κ : Fin w196953.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • w196953.w271790 i) ∉ Λ
  w834649 : w196953.w342662 ≤ w196953.ℓ
  w482009 : ∀ᶠ m in w947202, ∀ x ∈ w196953.w715144 S m, ∀ x' ∈ w196953.w715144 S m, w196953.h m x = w196953.h m x'
  h_bound : w196953.w342662 = w196953.ℓ → ∃ C : ℝ, ∀ᶠ m in w947202, ∀ x x' : X w196953.w417231 w196953.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖w196953.h m x - w196953.h m x'‖)
  encode : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → M.w287700 m (w196953.w334975 m x) (w196953.zeta m x)
  w199536 : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → w196953.w334975 m x = w196953.w334975 m x₀ → w196953.zeta m x = w196953.zeta m x₀ → x = x₀

def w662694 (M : v827334) (T : ℕ → ℝ) : Prop :=
  ∀ (S : v623521 M.K 0) (g : w282877 M), w211692.GL.w355979 T → w167928 M S g → w524132 T S → w211692.GL.w486910 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, w662836 S (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : v623521 M.K 0) (w196953 : v514832 M), w538744 S' S ∧ w524132 T S' ∧ w196953.Spec T S' g (w211692.GL.Loc T S) Pm

def w879621 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w196953.Spec T S g Λ Pm →
    (w524132 T S → w524132 T (w196953.w715144 S)) ∧
    (∀ (k : ℕ) (w759249 : Fin k → M.ι), w662836 (w196953.w715144 S) (w568793 T (w196953.eg ∘ w759249))) ∧
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w538744 (w196953.pull S S') S ∧ w524132 T (w196953.pull S S')

def w561667 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w196953.Spec T S g Λ Pm → ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w164883 T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ w211692.GL.Loc T (w196953.pull S S')

def w265439 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w196953.Spec T S g Λ Pm → w196953.w342662 = w196953.ℓ → 0 < w196953.ℓ →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) →
    (∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin w196953.w417231 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ w211692.GL.Loc T (w196953.pull S S')

def w803185 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w196953.Spec T S g Λ Pm → ∀ (k : ℕ) (w759249 : Fin k → M.ι), Function.Injective w759249 →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) →
    (∃ Dg : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (w196953.eg (w759249 i))) G = 0) →
    w523437 (w196953.pull S S') g (Finset.univ.image w759249)

def w172155 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M), w196953.Spec T S g Λ Pm →
    ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ y : ℂ → X w196953.w417231 w196953.ℓ, AnalyticAt ℂ y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), w196953.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![w196953.w334975 m (y s) e, w196953.w334975 m (y s) e'] H = 0) →
      w426494 M m x.1

def w907947 : Prop :=
  w172155 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M) (k : ℕ) (w759249 : Fin k → M.ι),
    w211692.GL.w355979 T → w167928 M S g → w196953.Spec T S g Λ Pm → w448496 S g Pm (Finset.univ.image w759249) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w211692.GL.w293371 w196953.f w196953.h (w196953.eg ∘ w759249)) → False

def w127170 : Prop :=
  w211692.B.w468327 → w172155 → w459733 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M) (k : ℕ)
    (w759249 : Fin k → M.ι) (δ : ℕ), M.v364617 → 1 ≤ k → Function.Injective w759249 → w211692.GL.w355979 T →
    w167928 M S g → w196953.Spec T S g Λ Pm → w448496 S g Pm (Finset.univ.image w759249) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w211692.GL.w713806 w196953.f w196953.h (w196953.eg ∘ w759249)) →
      ∃ (S'' : v623521 M.K 0) (g' : w282877 M), w538744 S'' (w196953.pull S S') ∧ w524132 T S'' ∧
        w167928 M S'' g' ∧ w484076 S'' g'

def w215857 : Prop :=
  w459733 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (k : ℕ) (w847787 : Finset M.ι),
    w211692.GL.w355979 T → w167928 M S g → w524132 T S → w956560 S g k → w847787.card = k →
    ∃ S' : v623521 M.K 0, w538744 S' S ∧ w524132 T S' ∧ (w523437 S' g w847787 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, w662836 S' (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) ∧
        w448496 S' g Pm w847787)

def w106782 (M : v827334) (T : ℕ → ℝ) : Prop :=
  ∀ (S : v623521 M.K 0) (g : w282877 M) (k : ℕ) (w847787 : Finset M.ι), w211692.GL.w355979 T → w167928 M S g → w524132 T S →
    w956560 S g k → w847787.card = k →
    ∃ S' : v623521 M.K 0, w538744 S' S ∧ w524132 T S' ∧ 1 ≤ k ∧
      (w523437 S' g w847787 ∨ ∃ g' : w282877 M, w167928 M S' g' ∧ w484076 S' g')

def w864944 : Prop :=
  w211692.F.w845065 → w211692.B.w468327 → w459733 → w648031 → w211692.GL.w823524 → w879621 → w561667 → w172155 → w907947 → w127170 →
    w215857 → w803185 → w265439 → ∀ (M : v827334) (T : ℕ → ℝ), M.v364617 → w662694 M T → w106782 M T

theorem w981683 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) : w956560 S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J w513829 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem w313344 {M : v827334} (S : v623521 M.K 0) (g : w282877 M) (hc : w484076 S g) :
    w956560 S g 0 := by
  refine ⟨1, le_rfl, fun J w513829 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using w513829)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (w519884 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => w519884 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (w519884 g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (w519884 g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def w129794 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ), w106782 M T → ∀ (S : v623521 M.K 0) (g : w282877 M),
    w211692.GL.w355979 T → w167928 M S g → w524132 T S → False

def w370804 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ), M.v364617 → w211692.F.w845065 → w211692.B.w468327 → w459733 → w648031 → w662694 M T →
    ∀ (S : v623521 M.K 0) (g : w282877 M), w211692.GL.w355979 T → w167928 M S g → w524132 T S → False

theorem w801354 (n1 : w211692.GL.w823524) (w781953 : w879621) (w558845 : w561667) (w969539 : w172155) (w164330 : w907947) (w799038 : w127170)
    (w152096 : w215857) (w695633 : w803185) (w715925 : w265439) (li : w864944) (w285968 : w129794) : w370804 := by
  intro M T hM w731930 w067924 pf pc fr S g hT hR hB
  exact w285968 M T (li w731930 w067924 pf pc n1 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925 M T hM fr) S g hT hR hB

abbrev w533961 (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev w775746 (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def v482476 {n k : ℕ} (ζ : w533961 n k → ℂ) : w533961 n k → ℂ :=
  Sum.elim (fun i => w211692.w478872 (ζ (Sum.inl i))) (fun j => w221971 (ζ (Sum.inr j)))

def w269027 {c c' : ℕ} (d : w775746 c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def w878056 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : w775746 c c' → ℂ) (ζ : w533961 n k → ℂ) : Prop :=
  (∀ F ∈ w413139, MvPolynomial.eval (v482476 ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, w269027 d e 0 0 * w269027 d e 1 1 - w269027 d e 0 1 * w269027 d e 1 0 ≠ 0 ∧
      w269027 d e 0 0 * ζ (Sum.inl (pr e).1) + w269027 d e 0 1 =
        ζ (Sum.inl (pr e).2) * (w269027 d e 1 0 * ζ (Sum.inl (pr e).1) + w269027 d e 1 1) ∧
      ((pr e).1 = (pr e).2 → w269027 d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def w235409 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : w775746 c c' → ℤ) (ζ : w533961 n k → ℂ) : Prop :=
  w878056 pr w413139 a (w519884 d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def w177288 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : w533961 n k → ℂ) : Prop :=
  ∃ (d : ℂ → w775746 c c' → ℂ) (ζ : ℂ → w533961 n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), w878056 pr w413139 a (d s) (ζ s)) ∧
    ∀ e e' : w775746 c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def w024267 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (w421579 : Finset (w533961 n k → ℂ)), (∀ ζ ∈ w421579, ∃ d : w775746 c c' → ℤ, w235409 pr w413139 T a d ζ) →
      c0 * T ^ ε < (w421579.card : ℝ) → ∃ p ∈ w421579, w177288 pr w413139 a p

def w391663 {n k : ℕ} (x : Fin (n + k) → ℂ) : w533961 n k → ℂ := fun v => x (finSumFinEquiv v)

def w780759 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : w533961 n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (w775746 c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : w775746 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : w775746 c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : w775746 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : w775746 c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : w775746 c c'))

def w942153 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : v827334 where
  K := n + k
  ι := w775746 c c'
  L := Fin c ⊕ Fin c'
  w287700 m d x := w878056 pr w413139 (a m) d (w391663 x)
  w161820 m d x := w235409 pr w413139 (T m) (a m) d (w391663 x)
  R l m x := w780759 pr (a m) (w391663 x) l

def w191406 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : w533961 n k → ℂ)
    (l : Fin c ⊕ Fin c'), (w780759 pr a ζ l).totalDegree ≤ 1

def w564678 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : w775746 c c' → ℂ) (ζ : w533961 n k → ℂ), w878056 pr w413139 a d ζ →
    ∀ l, MvPolynomial.eval d (w780759 pr a ζ l) = 0

def w011811 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : w775746 c c' → ℤ) (ζ ζ' : w533961 n k → ℂ),
    w235409 pr w413139 T a d ζ → w235409 pr w413139 T a d' ζ' → (∀ l, MvPolynomial.eval (w519884 d') (w780759 pr a ζ l) = 0) →
    w235409 pr w413139 T a d' ζ

theorem w506804 (h1 : w191406) (h2 : w564678) (h3 : w011811) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (w942153 pr w413139 T a).v364617 :=
  ⟨fun l m x => h1 n k c c' pr (a m) (w391663 x) l,
    fun m d x hR l => h2 n k c c' pr w413139 (a m) d (w391663 x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr w413139 (T m) (a m) d d' (w391663 x) (w391663 x') h h' hr⟩

def w079000 : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : v623521 (n + k) 0) (g : w282877 (w942153 pr w413139 T a)),
    w211692.GL.w355979 T → w167928 (w942153 pr w413139 T a) S g → w524132 T S → False) → w024267

def w916350 : Prop :=
  w459733 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : v623521 (n + k) 0) (g : w282877 (w942153 pr w413139 T a)),
    w211692.GL.w355979 T → w167928 (w942153 pr w413139 T a) S g → w524132 T S → w211692.GL.w486910 T S →
    ∃ (S' : v623521 (n + k) 0) (σ : Fin (n + k) → ℝ), w538744 S' S ∧ w524132 T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ w211692.GL.Loc T S →
        w662836 S' (fun m x => w435135 T m < σ j * (x.1 j).im)

def v514832.w758121 {M : v827334} (w196953 : v514832 M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : w196953.w342662 = w196953.ℓ) (w237090 : Fin w196953.ℓ → Fin w196953.w417231), ∀ (m : ℕ) (x : X w196953.w417231 w196953.ℓ) (l : Fin w196953.ℓ),
    w196953.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (w237090 l)

def w376861 : Prop :=
  w459733 → w648031 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (w413139 : Finset (MvPolynomial (w533961 n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : v623521 (n + k) 0) (g : w282877 (w942153 pr w413139 T a)) (σ : Fin (n + k) → ℝ),
    w211692.GL.w355979 T → w167928 (w942153 pr w413139 T a) S g → w524132 T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ w211692.GL.Loc T S →
      w662836 S (fun m x => w435135 T m < σ j * (x.1 j).im)) →
    ∀ (Pm : w775746 c c' → ℕ → MvPolynomial (w775746 c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, w662836 S (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) →
      ∃ (S' : v623521 (n + k) 0) (w196953 : v514832 (w942153 pr w413139 T a)), w538744 S' S ∧ w524132 T S' ∧
        w196953.Spec T S' g (w211692.GL.Loc T S) Pm ∧ w196953.w758121 T

def w580103 : Prop :=
  w211692.GL.w755398 → w211692.GL.w141807 → w211692.GL.w839776 → w211692.F.w366484 → w211692.F.w240865 → w211692.F.w328232 → w211692.F.w463443 →
    w211692.F.w091650 → w376861

theorem w833402 (w074350 : w916350) (w731638 : w376861) (pf : w459733) (pc : w648031) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : w662694 (w942153 pr w413139 T a) T := by
  intro S g hT hR hB hM Pm δ w795580 w307406
  obtain ⟨S1, σ, hs1, hB1, hσ, w401600, hL⟩ := w074350 pf n k c c' pr w413139 T a S g hT hR hB hM
  have w214820 : w211692.GL.Loc T S1 = w211692.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨w649985, w196953, w344415, w347809, hF, -⟩ := w731638 pf pc n k c c' pr w413139 T a S1 g σ hT (w758804 hR hs1) hB1
    hσ w401600 (fun j hj => hL j (by rwa [w214820] at hj)) Pm δ w795580 (fun e => w758804 (w307406 e) hs1)
  refine ⟨w649985, w196953, fun m => (w344415 m).trans (hs1 m), w347809, ?_⟩
  rw [← w214820]
  exact hF

theorem w370790 (w731930 : w211692.F.w845065) (w067924 : w211692.B.w468327) (pf : w459733) (pc : w648031) (desc : w370804)
    (st : w079000) (h1 : w191406) (h2 : w564678) (h3 : w011811) (w074350 : w916350) (w731638 : w376861) : w024267 :=
  st fun _ _ _ _ pr w413139 T a S g hT hR hB =>
    desc (w942153 pr w413139 T a) T (w506804 h1 h2 h3 pr w413139 T a) w731930 w067924 pf pc
      (w833402 w074350 w731638 pf pc pr w413139 T a) S g hT hR hB

def w969413 : Prop :=
  w211692.F.w845065 → w211692.B.w468327 → w459733 → w648031 → w211692.GL.w823524 → w879621 → w561667 → w172155 → w907947 → w127170 →
    w215857 → w803185 → w265439 → w864944 → w129794 → w079000 → w191406 → w564678 → w011811 → w916350 → w376861 → w024267

theorem w066887 : w969413 := by
  intro w731930 w067924 pf pc n1 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925 li w285968 st h1 h2 h3 w074350 w731638
  exact w370790 w731930 w067924 pf pc (w801354 n1 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925 li w285968) st h1 h2 h3 w074350 w731638

end

end w211692.w026710
