module
public import P.M93139
public import P.M98778

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.v534810
open w357961 w357961.w560388.w846893 MvPolynomial NumberField IsDedekindDomain Filter
open w439130.w966260.Core w439130.w966260.v542217

def v992012 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def w596923 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, v992012 g (q.coeff k)
def w381917 (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : w851393 γ ι η ζ φ) : Prop :=
  v992012 g 𝒜.D ∧ w596923 g 𝒜.W ∧ (∀ f, w596923 g (𝒜.be f)) ∧ (∀ f i, w596923 g (𝒜.y f i)) ∧
    (∀ f i, w596923 g (𝒜.w456816 f i)) ∧ (∀ f i, w596923 g (𝒜.w646542 f i)) ∧ ∀ f i, w596923 g (𝒜.w476996 f i)
def w674945 (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) : Prop :=
  v992012 g 𝓜.dl ∧ w596923 g 𝓜.W ∧ (∀ f, w596923 g (𝓜.el f)) ∧ (∀ f, w596923 g (𝓜.mp f)) ∧
    ∀ β, v992012 g (𝓜.P β)

theorem w692499 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, v992012 g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem w562374 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, w596923 g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => w692499 (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem w225784 {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : w851393 γ ι η ζ φ) :
    ∀ᶠ g in atTop, w381917 g 𝒜 :=
  (w692499 _).and <| (w562374 _).and <|
    (eventually_all.2 fun _ => w562374 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => w562374 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => w562374 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => w562374 _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => w562374 _)

theorem w691100 {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : v827334 γ s Φ B) :
    ∀ᶠ g in atTop, w674945 g 𝓜 :=
  (w692499 _).and <| (w562374 _).and <|
    (eventually_all.2 fun _ => w562374 _).and <|
    (eventually_all.2 fun _ => w562374 _).and (eventually_all.2 fun _ => w692499 _)

def w333928 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : w007973 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    w445050 p K n (β := β) den ≠ 0 → v734020 p K n den num e u k P → ∃ 𝒳, w808508 p K n den num e u a t κ E k' P 𝒳
def w311403 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → v665907 k Q J den → (∀ l, v665907 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, v023688 (z (.inl (u f))) / J → M ≠ 0 → v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ w271546 p _ (w080701.w702044 p) τ γ,
        v734020 p (w080701.w702044 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ v665907 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def w902329 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ n C w568087 k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * v023688 (c g) ≤ J) → 𝒜.w165908 c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → w294026 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.w646542 f i).map (w294026 c t)).Separable) →
      M ≠ 0 → v023688 M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → w682678 L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (w294026 c (w851393.v749107 t L))).Splits →
        (∀ f i, ((𝒜.w646542 f i).map (w294026 c (w851393.v749107 t L))).Splits) → w634623 c (w851393.v749107 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.v996149 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.w491099 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.w011396 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.w598983 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, w581013 (w q) (𝒜.w139685 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.w491099 c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.w011396 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (w628036 (w q) q (𝒜.v996149 c t ϑ (cls q)) - 1 - if 𝒜.w598983 (cls q) then (C * (w568087 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : φ → v129527 (w080701.w702044 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ w271546 p _ _ 1 k ∧ ∀ f, R f ∈ w271546 p _ _ 1 k ∧
              R f ∈ w271546 p _ _ (Sum.elim 0 1) w568087 ∧ 𝒜.w042895 c p n f Q₀ (R f)) →
        v667774 κ m J fun l => t (.inl l)
def w382122 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * v023688 (c g) ≤ J) → 𝓜.w165908 c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → w294026 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (w294026 c t)).Separable) →
      E ≠ 0 → Q * v023688 E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → w682678 L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (w294026 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (w294026 c fun i => (t i : L))).Splits) → w634623 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, w581013 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val c t ϑ (𝓜.w353116 (β q))) - 𝓜.v874003 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.w353116 βi))‖ →
        v667774 κ m J t

def w066775 (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    w311403 α β σ φ n k (w927159 g) m (w668957 g m) (w668957 g m)
def w116022 (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    w679151 σ ν ζ φ n k (w927159 g) m (w668957 g m) (w668957 g m)
def w021650 (w630835 : ℕ → ℕ → ℕ) (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (w568087 k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.w646542 f i).natDegree ≤ δ) →
    δ + n + w568087 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → w381917 g 𝒜 → w902329 𝒜 δ n (w630835 δ n) w568087 k (w927159 g) m (w668957 g m) (w668957 g m)
def w537669 (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → w674945 g 𝓜 →
    w382122 𝓜 k (w927159 g) m (w668957 g m) (w668957 g m)

theorem w800480 : w008143 ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, w333928 s n k t a κ E k' :=
  Iff.rfl

variable {w630835 : ℕ → ℕ → ℕ} {w927159 : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ}

theorem w066775.w729032 (h : w066775 w927159 w668957) : w249689 :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem w116022.v662648 (h : w116022 w927159 w668957) : w682469 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem w021650.w687089 (h : w021650 w630835 w927159 w668957) : w761190 := by
  intro δ n hn
  refine ⟨w630835 δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 w568087 k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + w568087 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (w225784 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 w568087 k g m hn hk hW hm hg hb⟩⟩

theorem w537669.w393737 (h : w537669 w927159 w668957) : w950512 := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (w691100 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def w509768 (size : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (w668957 (size g) m + 1) * size g
def w059584 (w927159 : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, w109773 B → w066775 w927159 fun g m => (B (size g m) + 1) * size g m
def w132650 (size : ℕ → ℕ) : Prop :=
  ∀ (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), w066775 w927159 w668957 → w116022 (w927159 ∘ size) (w509768 size w668957)
def w204466 (w630835 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), w116022 w927159 w668957 → w021650 w630835 (w927159 ∘ size) (w509768 size w668957)
def w408817 (w630835 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), w021650 w630835 w927159 w668957 → w537669 (w927159 ∘ size) (w509768 size w668957)

theorem w592153 {B : ℕ → ℕ} {w548175 : ℕ → ℕ → ℕ} {size₁ size₂ w999568 : ℕ → ℕ} (hB : w109773 B)
    (h₀ : w059584 w927159 w548175) (h₁ : w132650 size₁) (h₂ : w204466 w630835 size₂) (h₃ : w408817 w630835 w999568) :
    w537669 (((w927159 ∘ size₁) ∘ size₂) ∘ w999568) (w509768 w999568 (w509768 size₂ (w509768 size₁
      fun g m => (B (w548175 g m) + 1) * w548175 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end w439130.w966260.v534810
