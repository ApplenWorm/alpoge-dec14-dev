import Mathlib
import P.M83831
import P.M51396
import P.M40516
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL

noncomputable section

open Filter Topology w211692.F

structure w704127 where
  n : ℕ
  w413139 : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  w145145 : Finset (Fin n)
  w824370 : ∀ i, a (a i) = a i
  w906346 : ∀ i, a i ∈ w145145 → i ∈ w145145

abbrev w932335 (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev w663326 (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev w282877 (n : ℕ) : Type := ℕ → X n 0 → w663326 n

def toC {n : ℕ} (g : w663326 n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : w663326 n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def w885293 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : w932335 n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def w846751 {n : ℕ} (g : w663326 n) : w932335 n → ℂ := w885293 (toC g)

def w014867 (D : w704127) (T : ℝ) (N : Fin D.n → ℕ) (g : w663326 D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    w046545 D.w413139 D.a D.w145145 (toR g) z

def w355979 (T : ℕ → ℝ) : Prop := Tendsto T w947202 atTop ∧ ∀ m, 1 ≤ T m

def w167928 (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n) : Prop :=
  w662836 S (fun m x => w014867 D (T m) (N m) (g m x) x.1 ∧ ¬ w676963 D.w413139 D.a D.w145145 x.1)

def w484076 {n : ℕ} (S : v623521 n 0) (g : w282877 n) : Prop :=
  ∀ᶠ m in w947202, ∃ g₀ : w663326 n, ∀ x ∈ S m, g m x = g₀

def w933225 {n : ℕ} (δ : ℕ) (S : v623521 n 0) (g : w282877 n) (J : Finset (w932335 n)) : Prop :=
  ∀ᶠ m in w947202, ∃ G : MvPolynomial (w932335 n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (w846751 (g m x)) G = 0

def w523437 {n : ℕ} (S : v623521 n 0) (g : w282877 n) (J : Finset (w932335 n)) : Prop := ∃ δ : ℕ, w933225 δ S g J

def w956560 {n : ℕ} (S : v623521 n 0) (g : w282877 n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (w932335 n), J.card = k + 1 → w933225 δ S g J

def w735241 {n : ℕ} (j : w932335 n) (G : MvPolynomial (w932335 n) ℂ) : MvPolynomial (w932335 n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def w885809 : Prop :=
  (∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n),
    w355979 T → w167928 D T N S g → w524132 T S → False) → w211692.w147117

def w744651 (D : w704127) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.w145145)

def w850929 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def w847895 : Prop :=
  w459733 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n),
    w355979 T → w167928 D T N S g → w524132 T S →
    ∃ (S' : v623521 D.n 0) (Ti : Finset (Fin D.n)), w538744 S' S ∧ w524132 T S' ∧ Ti ⊆ w744651 D ∧
      w662836 S' (fun m x => ∀ i ∈ w744651 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def w404306 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Ti : Finset (Fin D.n)), w355979 T → w167928 D T N S g → Ti ⊆ w744651 D →
    w662836 S (fun m x => ∀ i ∈ w744651 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    w662836 S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def w691539 : Prop :=
  w459733 → w648031 → w850929 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0)
    (g : w282877 D.n) (I : Finset (Fin D.n)), w355979 T → w167928 D T N S g → w524132 T S →
    w662836 S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : v623521 D.n 0) (w141433 w396367 : ℕ → Fin D.n → ℤ), w538744 S' S ∧ w524132 T S' ∧
      w662836 S' (fun m x => ∀ i ∈ I, g m x i 0 0 = w141433 m i ∧ g m x i 1 1 = w396367 m i)

def w262278 (D : w704127) (T : ℕ → ℝ) (S : v623521 D.n 0) (g : w282877 D.n) (I : Finset (Fin D.n))
    (w141433 w396367 : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.w145145 ∧
    w662836 S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = w141433 m i ∧ g m x i 1 1 = w396367 m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def w683389 {n : ℕ} (T : ℕ → ℝ) (S : v623521 n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in w947202, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : v623521 n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := w683389 T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨w171972, h2⟩ := hν η hη
    refine ⟨C1 + w171972, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, w009678⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (w009678 x hx)
    have e2 : (C1 + w171972) * T m ^ η = C1 * T m ^ η + w171972 * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def w486910 {n : ℕ} (T : ℕ → ℝ) (S : v623521 n 0) : Prop :=
  ∀ S' : v623521 n 0, w538744 S' S → w524132 T S' → Loc T S' = Loc T S

def w823524 : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : v623521 n 0), w524132 T S → ∃ S' : v623521 n 0, w538744 S' S ∧ w524132 T S' ∧ w486910 T S'

theorem w926529 {n : ℕ} {T : ℕ → ℝ} {S S' : v623521 n 0} (h : w486910 T S) (hs : w538744 S' S)
    (hb : w524132 T S') : w486910 T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def w295251 : Prop :=
  w459733 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n),
    w355979 T → w167928 D T N S g → w524132 T S → w486910 T S →
    ∃ S' : v623521 D.n 0, w538744 S' S ∧ w524132 T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → w662836 S' (fun m x => w435135 T m < (x.1 j).im)

def w167221 (D : w704127) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  w289926 z ∈ w122918 D.w413139 ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.w145145 → G i 1 0 ≠ 0)

structure v514832 (D : w704127) where
  w417231 : ℕ
  ℓ : ℕ
  w342662 : ℕ
  w173738 : ℕ
  emb : ℕ → X D.n 0 → X w417231 ℓ
  w334975 : ℕ → X w417231 ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X w417231 ℓ → Fin D.n → ℂ
  f : Fin w173738 → ℕ → X w417231 ℓ → ℂ
  h : ℕ → X w417231 ℓ →ₗ[ℂ] (Fin w342662 → ℂ)
  eg : w932335 D.n → Fin w417231
  w586492 : ℕ → w932335 D.n → ℤ
  w271790 : Fin ℓ → Fin D.n → ℚ

open Classical in
def v514832.w715144 {D : w704127} (w196953 : v514832 D) (S : v623521 D.n 0) : v623521 w196953.w417231 w196953.ℓ :=
  fun m => (S m).image (w196953.emb m)

open Classical in
def v514832.pull {D : w704127} (w196953 : v514832 D) (S : v623521 D.n 0) (S' : v623521 w196953.w417231 w196953.ℓ) : v623521 D.n 0 :=
  fun m => (S m).filter (fun x => w196953.emb m x ∈ S' m)

structure v514832.Spec {D : w704127} (w196953 : v514832 D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0)
    (g : w282877 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (w196953.emb m) (S m : Set (X D.n 0))
  base : Base T (w196953.w715144 S)
  w261823 : ∀ i, w670009 T (w196953.w715144 S) (w196953.f i)
  w206765 : ∀ i, w662836 (w196953.w715144 S) (fun m x => w196953.f i m x = 0)
  w674636 : ∀ e, ∃ i, ∀ m x, w196953.f i m x = MvPolynomial.eval (w885293 (w196953.w334975 m x)) (Pm e m)
  w281465 : ∀ m, ∀ x ∈ S m, w196953.w334975 m (w196953.emb m x) = toC (g m x)
  w782393 : ∀ m, ∀ x ∈ S m, w196953.zeta m (w196953.emb m x) = x.1
  w298176 : Function.Injective w196953.eg
  w254282 : ∀ m x (e : w932335 D.n),
    w885293 (w196953.w334975 m x) e = (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (w196953.eg e)
  w232487 : ∃ C : ℝ, ∀ᶠ m in w947202, ∃ (w065344 : Fin D.n → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, w196953.zeta m x = w065344 + w061356 x) ∧ ∀ x, ‖w061356 x‖ ≤ T m ^ C * ‖x‖
  w689330 : ∀ m x, x.2 = fun i => ∑ j, ((w196953.w271790 i j : ℚ) : ℂ) * w196953.zeta m x j
  w888895 : w196953.ℓ + Module.finrank ℚ Λ = D.n
  w826657 : ∀ κ : Fin w196953.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • w196953.w271790 i) ∉ Λ
  w834649 : w196953.w342662 ≤ w196953.ℓ
  w482009 : ∀ᶠ m in w947202, ∀ x ∈ w196953.w715144 S m, ∀ x' ∈ w196953.w715144 S m, w196953.h m x = w196953.h m x'
  h_bound : w196953.w342662 = w196953.ℓ → ∃ C : ℝ, ∀ᶠ m in w947202, ∀ x x' : X w196953.w417231 w196953.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖w196953.h m x - w196953.h m x'‖)
  encode : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → w167221 D (w196953.w334975 m x) (w196953.zeta m x)
  w199536 : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → w196953.w334975 m x = w196953.w334975 m x₀ → w196953.zeta m x = w196953.zeta m x₀ → x = x₀

def w792351 : Prop :=
  w459733 → w648031 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (I : Finset (Fin D.n)) (w141433 w396367 : ℕ → Fin D.n → ℤ),
    w355979 T → w167928 D T N S g → w524132 T S → w262278 D T S g I w141433 w396367 →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      w662836 S (fun m x => w435135 T m < (x.1 j).im)) →
    ∀ (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, w662836 S (fun m x => MvPolynomial.eval (w846751 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : v623521 D.n 0) (w196953 : v514832 D), w538744 S' S ∧ w524132 T S' ∧ w196953.Spec T N S' g (Loc T S) Pm

def w755398 : Prop :=
  w459733 → w648031 → ∀ (α : Type) (T : ℕ → ℝ), w355979 T → ∀ (S : w211555 α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in w947202, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    w524132 T S → ∃ (S' : w211555 α) (x0 : ℕ → α) (η' : ℝ), w538744 S' S ∧ w524132 T S' ∧ 0 < η' ∧
      (∀ᶠ m in w947202, x0 m ∈ S' m) ∧ ∀ i, w662836 S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def w141807 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), w355979 T → ∀ S : v623521 N ℓ, Base T S →
    ∀ (w065344 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in w947202, ‖w221971 (w065344 m)‖ ≤ 1 / 2) ∨
        w662836 S (fun m x => w435135 T m < (w065344 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      w670009 T S (fun m x => φ (w221971 (w065344 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def w603200 : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), w355979 T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in w947202, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (w342662 : ℕ) (w774279 : Fin w342662 → Fin n) (ρ : ℕ → Fin n → Fin w342662 → ℚ), w342662 ≤ ℓ ∧
      (∀ᶠ m in w947202, ∀ i, ε m i = ∑ k, ρ m i k • ε m (w774279 k)) ∧
      (w342662 = ℓ → ∃ C' : ℝ, ∀ᶠ m in w947202, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (w774279 k) l : ℚ) : ℂ) * E l‖)

def w839776 : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun w186285 : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + w186285.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * w186285.2 i

def w405108 : Prop :=
  w755398 → w141807 → w603200 → w839776 → w211692.F.w366484 → w211692.F.w240865 → w211692.F.w328232 → w211692.F.w463443 → w211692.F.w091650 → w792351

def w879621 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w355979 T → w196953.Spec T N S g Λ Pm →
    (w524132 T S → w524132 T (w196953.w715144 S)) ∧
    (∀ (k : ℕ) (w759249 : Fin k → w932335 D.n), w662836 (w196953.w715144 S) (w568793 T (w196953.eg ∘ w759249))) ∧
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w538744 (w196953.pull S S') S ∧ w524132 T (w196953.pull S S')

def w561667 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w355979 T → w196953.Spec T N S g Λ Pm → ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w164883 T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (w196953.pull S S')

def w265439 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w355979 T → w196953.Spec T N S g Λ Pm → w196953.w342662 = w196953.ℓ → 0 < w196953.ℓ →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) →
    (∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin w196953.w417231 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (w196953.pull S S')

def w803185 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w355979 T → w196953.Spec T N S g Λ Pm → ∀ (k : ℕ) (w759249 : Fin k → w932335 D.n), Function.Injective w759249 →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) →
    (∃ Dg : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (w196953.eg (w759249 i))) G = 0) →
    w523437 (w196953.pull S S') g (Finset.univ.image w759249)

def w172155 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w196953.Spec T N S g Λ Pm →
    ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ y : ℂ → X w196953.w417231 w196953.ℓ, AnalyticAt ℂ y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), w196953.zeta m (y s) = x.1) →
      (∀ e e' : w932335 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![w885293 (w196953.w334975 m (y s)) e, w885293 (w196953.w334975 m (y s)) e'] H = 0) →
      w676963 D.w413139 D.a D.w145145 x.1

def w956476 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D),
    w196953.Spec T N S g Λ Pm →
    ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ y : ℂ → X w196953.w417231 w196953.ℓ, ContinuousAt y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x) ∧
        w196953.w334975 m (y s) = w196953.w334975 m (w196953.emb m x) ∧ w196953.zeta m (y s) = w196953.zeta m (w196953.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = w196953.emb m x

theorem w696905 : w956476 := by
  intro D T N S g Λ Pm w196953 hF
  filter_upwards [hF.w199536] with m hm
  intro x hx y hy hy0 w000881
  have hx' : w196953.emb m x ∈ w196953.w715144 S m := by
    unfold v514832.w715144
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (w196953.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), w000881] with s hs1 w344415
  exact hs1 w344415.1 w344415.2.1 w344415.2.2.1 w344415.2.2.2

def w032854 : Prop :=
  ∀ (n : ℕ) (w847787 : Finset (w932335 n)) (δ : ℕ), 1 ≤ δ → ∀ G : w932335 n → MvPolynomial (w932335 n) ℂ,
    (∀ j, j ∉ w847787 → G j ≠ 0 ∧ (G j).vars ⊆ insert j w847787 ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (w932335 n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ w847787 → G j ∈ P) ∧
        ∀ F : MvPolynomial (w932335 n) ℂ, F.vars ⊆ w847787 → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem w498351 (hC : w211692.B.w468327) : w032854 := by
  intro n w847787 δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ w847787 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑w847787 : Set (w932335 n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (w932335 n) w847787 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (w932335 n) ℂ))) ⊆ w211692.B.w109742 w847787 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [w211692.B.w109742, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (w932335 n) = 4 * n := by
    simp only [w932335, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (w932335 n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (w211692.B.w109742 w847787 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (w932335 n) - w847787.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def w448496 {n : ℕ} (S : v623521 n 0) (g : w282877 n) (Pm : w932335 n → ℕ → MvPolynomial (w932335 n) ℂ)
    (w847787 : Finset (w932335 n)) : Prop :=
  ∀ j, j ∉ w847787 → ∀ᶠ m in w947202, (Pm j m).vars ⊆ insert j w847787 ∧
    ∀ x ∈ S m, MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0

def w293371 {N ℓ a w625884 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def w713806 {N ℓ a w625884 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def w907947 : Prop :=
  w172155 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D)
    (k : ℕ) (w759249 : Fin k → w932335 D.n),
    w355979 T → w167928 D T N S g → w196953.Spec T N S g Λ Pm → w448496 S g Pm (Finset.univ.image w759249) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w293371 w196953.f w196953.h (w196953.eg ∘ w759249)) → False

def w127170 : Prop :=
  w032854 → w172155 → w459733 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0)
    (g : w282877 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (w196953 : v514832 D) (k : ℕ) (w759249 : Fin k → w932335 D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective w759249 → w355979 T → w167928 D T N S g → w196953.Spec T N S g Λ Pm →
    w448496 S g Pm (Finset.univ.image w759249) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w713806 w196953.f w196953.h (w196953.eg ∘ w759249)) →
      ∃ (S'' : v623521 D.n 0) (g' : w282877 D.n), w538744 S'' (w196953.pull S S') ∧ w524132 T S'' ∧
        w167928 D T N S'' g' ∧ w484076 S'' g'

def w215857 : Prop :=
  w459733 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n)
    (k : ℕ) (w847787 : Finset (w932335 D.n)), w355979 T → w167928 D T N S g → w524132 T S → w956560 S g k →
    w847787.card = k →
    ∃ S' : v623521 D.n 0, w538744 S' S ∧ w524132 T S' ∧ (w523437 S' g w847787 ∨
      ∃ (Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, w662836 S' (fun m x => MvPolynomial.eval (w846751 (g m x)) (Pm e m) = 0)) ∧
        w448496 S' g Pm w847787)

def w106782 : Prop :=
  ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n) (k : ℕ)
    (w847787 : Finset (w932335 D.n)), w355979 T → w167928 D T N S g → w524132 T S → w956560 S g k → w847787.card = k →
    ∃ S' : v623521 D.n 0, w538744 S' S ∧ w524132 T S' ∧ 1 ≤ k ∧
      (w523437 S' g w847787 ∨ ∃ g' : w282877 D.n, w167928 D T N S' g' ∧ w484076 S' g')

def w864944 : Prop :=
  w211692.F.w845065 → w032854 → w459733 → w648031 → w850929 → w847895 → w404306 → w691539 → w823524 → w295251 → w792351 → w879621 →
    w561667 → w172155 → w907947 → w127170 → w215857 → w803185 → w265439 → w106782

theorem w981683 {n : ℕ} (S : v623521 n 0) (g : w282877 n) : w956560 S g (4 * n) := by
  refine ⟨1, le_rfl, fun J w513829 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (w932335 n) = n * (2 * 2) := by simp [w932335, Fintype.card_prod, Fintype.card_fin]
  omega

def w724353 : Prop := ∀ (n : ℕ) (S : v623521 n 0) (g : w282877 n), w484076 S g → w956560 S g 0

theorem w070385 : w724353 := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J w513829 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using w513829)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (w846751 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => w846751 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (w846751 g₀ e) : MvPolynomial (w932335 n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (w932335 n) ℂ).totalDegree
            (MvPolynomial.C (w846751 g₀ e) : MvPolynomial (w932335 n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def w129794 : Prop :=
  w106782 → ∀ (D : w704127) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : v623521 D.n 0) (g : w282877 D.n),
    w355979 T → w167928 D T N S g → w524132 T S → False

def w817985 : Prop :=
  w211692.F.w845065 → w032854 → w459733 → w648031 → w885809 → w850929 → w847895 → w404306 → w691539 → w823524 → w295251 → w792351 →
    w879621 → w561667 → w172155 → w907947 → w127170 → w215857 → w803185 → w265439 → w864944 → w129794 → w211692.w147117

theorem w188258 : w211692.GL.w817985 := by
  intro w731930 w120277 pf pc st w604141 w803248 w717189 w860057 n1 w074350 w731638 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925 li w285968
  exact st (w285968 (li w731930 w120277 pf pc w604141 w803248 w717189 w860057 n1 w074350 w731638 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925))

end

end w211692.GL
