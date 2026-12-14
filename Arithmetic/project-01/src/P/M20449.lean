import P.M62199
import P.M21129

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

variable {n : ℕ}

def w377796 (a : ℕ) {Z : w990568 n} (Γ : Z.M → ℂ) (c : w289150 n Z.M) (y : E n) : ℂ := (v511422 (toP c y)).det ^ a * Γ (c.symm y)

def w145366 (a : ℕ) (Z : w990568 n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : w289150 n Z.M, w660551 c ∧ x ∈ c.source ∧ w608761 (w377796 a Γ c) (c x)

def w938593 {Y Z : w990568 n} (π : Y.M → Z.M) (c' : w289150 n Y.M) (c : w289150 n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure v372544 (a : ℕ) (Z : w990568 n) (Γ : Z.M → ℂ) (Y : w990568 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  w258717 : w145366 a Z Γ
  w667821 : ∀ y : Y.M, w938593 π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : v256876 (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def w813107 (a : ℕ) {Z₀ Z : w990568 n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M), w660551 c₀ ∧ w660551 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (v511422 (toP c (c (Φ x')))).det * ρ x' / (v511422 (toP c₀ (c₀ x'))).det) x

def w283791 (Z : w990568 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, v113175 μ c W x ∧
  w693941 (w646849 Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, v024928 k φ y = ∑ j, W y j * w646849 Z.g c y j k
def w072862 (Z : w990568 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, w660551 c → x ∈ c.source →
  v113175 μ c (w996800 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, v024928 k (f ∘ c.symm) (c x) = ∑ j, w996800 w c (c x) j * w646849 Z.g c (c x) j k

def w507061 (p : ∀ (n _a : ℕ) (Z : w990568 n) (w434286 : Z.M → ℂ) (Y : w990568 n) (w423293 : Y.M → Z.M) (w833269 : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : w990568 n) (Γ : Z.M → ℂ) (Y : w990568 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), v372544 a Z Γ Y π Ω → p n a Z Γ Y π Ω

def w871099 : Prop := ∀ (n a : ℕ) (Z : w990568 n) (Γ : Z.M → ℂ), w145366 a Z Γ →
  (∀ (c : w289150 n Z.M) x, w660551 c → x ∈ c.source → w608761 (w377796 a Γ c) (c x) ∧ w377796 a Γ c (c x) ≠ 0 ∧
    (∀ c' : w289150 n Z.M, w660551 c' → x ∈ c'.source → (v511422 (toP c (c x))).det = (v511422 (toP c' (c' x))).det *
      (v511422 (v159054 c c' (c x))).det ∧ w608761 (fun y => (v511422 (v159054 c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = w377796 a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ w608761 r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = w377796 a Γ c y) ∧
  ∀ Γ', w145366 a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def w041309 : Prop := ∀ (n a : ℕ) (Z : w990568 n) (Γ : Z.M → ℂ), w145366 a Z Γ →
  ∃ (Y : w990568 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), v372544 a Z Γ Y π Ω

def w875126 : Prop := w507061 fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : w289150 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ w938593 π c' c) ∧
  (∀ c' (c : w289150 n Z.M), w938593 π c' c → (w660551 c → w660551 c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ w255332 c' z = w255332 c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, v113175 μ c W (π y) → v113175 (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (w645109 μ → w645109 (μ ∘ π)) ∧ (w148085 μ → w148085 (μ ∘ π)) ∧ (w283791 Z μ → w283791 Y (μ ∘ π))) ∧
  ∀ (c : w289150 n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → w289150 n Y.M, (∀ i, w938593 π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def w369701 : Prop := w507061 fun n a Z Γ Y π _ => ∀ (Z₀ : w990568 n) Γ₀ (Y₀ : w990568 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  v372544 a Z₀ Γ₀ Y₀ π₀ Ω₀ → w813107 a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def w717908 : Prop := w507061 fun n a Z _ Y π _ => ∀ (Z₀ : w990568 n) Γ₀ (Y₀ : w990568 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  v372544 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (w844029 Φ → w844029 Ψ) ∧ (w244907 Φ → w244907 Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, v113175 μ c W (Φ x) ∧ v113175 μ₀ (v037707 Φ c) W x) →
      ∀ y, ∃ c W, v113175 (μ ∘ π) c W (Ψ y) ∧ v113175 (μ₀ ∘ π₀) (v037707 Ψ c) W y

def w712530 : Prop := ∀ (n a : ℕ) (Z₀ Z : w990568 n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), w145366 a Z₀ Γ₀ →
  w145366 a Z Γ → (w844029 Φ → w813107 a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', w145366 a Z₀ Γ₀' → w145366 a Z Γ' → w813107 a Γ₀' Γ' Φ → w813107 a Γ₀ Γ Φ

def w114228 : Prop := ∀ n a : ℕ, w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, w145366 a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : w289150 n (Z s).M) (c : ∀ t : O, w289150 n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ w660551 c₀ ∧ (∀ t, w660551 (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ w377796 a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, w813107 a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def w379531 : Prop := ∀ (n : ℕ) (Z₀ : w990568 n), w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n) Φ μ,
  w111623 O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → w111623 O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : w990568 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → w990568 n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), v372544 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, v372544 a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → w111623 O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def w012103 : Prop := w507061 fun _ _ Z _ Y π _ => ∀ μ, w072862 Y (μ ∘ π) → w072862 Z μ

variable {N : ℕ} {J : Type}

def w045006 (a e : ℕ) (G : J → w704041 N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → w704041 N) {Z : w990568 n} (ε : Z.M → w427199 N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : w289150 n Z.M) p x, w660551 c → w478944 G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, w377796 a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (v078156 p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def w230823 : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → w704041 N) (Z : w990568 n) (ε : Z.M → w427199 N) γ, 0 < a → v547096 d G Z ε →
  w487496 n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, w145366 a Z Γ ∧ w045006 a e G γ ε Γ

def w317489 : Prop := w634080 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, w678736 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def w100290 : Prop := w634080 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, w678736 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', w111623 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' t v - μ)

def w458720 : Prop := w634080 fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, w145366 a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', w111623 O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' t v - μ)) ∧
      ∀ t : O, w813107 a (Γ s) (Γ t) (Φ t)

def w612581 (n d a : ℕ) (θ : v821188 N J) : Prop := ∃ (m : ℕ) (𝒢 : w451715 n (Fin m → ℂ)) (Z Y : (J → w704041 N) → w990568 n)
  (ε : ∀ G, (Z G).M → w427199 N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, v827334 𝒢 (Y G)), ∀ G, (∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N) (Γ' : Z'.M → ℂ), v547096 d G Z' ε' ∧ w145366 a Z' Γ') →
    v547096 d G (Z G) (ε G) ∧ v372544 a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).v857391 = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] w807669), (K G).P.w012146 b ∧
        ∀ ξ μ, w473805 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (v821038 (w718061 b ((K G).w076561 (μ ∘ π G))))

def w801112 (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (w217599 : v821188 N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : v821188 N J), 0 < a → w612581 n d a θ → q n N d a J θ

def w554343 : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : v821188 N J, w612581 n d a θ
def w983992 : Prop := w801112 fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, w675311.w505523 n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ w467075 n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪w456816 d θ G t v, w456816 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪v821038 (θ' t v), v821038 (θ' t w)⟫_ℂ
def w922499 : Prop := w801112 fun n _ d a _ _ θ => ∃ c, w675311.w869881 n d a 0 c θ
def w735606 : Prop := w801112 fun n _ d a _ _ θ => w659242 n d a 0 θ

structure w240972 : Prop extends v426013 where
  (w214124 : w313805) (w778853 : w736837) (w468464 : w170231) (w441309 : w960306) (w803503 : w938512) (w544509 : v947285) (w864864 : w605949)
  (w854356 : w366316) (w002806 : w869441) (w358809 : w709329) (w502780 : w731581) (w286417 : w604607) (w308390 : w943419) (w725849 : v714409)

structure w192960 : Prop extends w240972 where
  (w352017 : w041309) (w926680 : w875126) (w569026 : w369701) (w632733 : w717908) (w882381 : w712530) (w044419 : w379531) (w759631 : w012103)
  (w590009 : w230823) (w311204 : w458720)

structure w220152 : Prop where
  w492572 : v285448 → w871099
  w352017 : v285448 → w871099 → w041309
  w926680 : v285448 → w875126
  w569026 : v285448 → w871099 → w875126 → w369701
  w632733 : v285448 → w875126 → w717908
  w882381 : v285448 → w871099 → w712530
  w447439 : v285448 → w871099 → w114228
  w044419 : v285448 → w875126 → w717908 → w379531
  w759631 : v285448 → w875126 → w012103
  w590009 : w240972 → w230823
  w916073 : w240972 → w317489
  w824680 : w240972 → w100290
  w311204 : w240972 → w230823 → w317489 → w100290 → w712530 → w114228 → w379531 → w458720
  w816114 : w192960 → w554343
  w810565 : w192960 → w983992
  w079599 : w192960 → w983992 → w922499
  w108164 : w192960 → w735606

theorem w280261.w942613 (R : w280261) (o : v426013) : w240972 :=
  have co := R.w544509 R.w725849
  have w161593 := R.w864864 R.w214124 R.w778853 R.w468464 R.w441309 co
  have cl := R.w358809 R.w214124 R.w778853
  ⟨o, R.w214124, R.w778853, R.w468464, R.w441309, R.w803503 R.w725849 R.w214124 R.w778853 R.w468464 R.w441309, co, w161593, R.w854356, R.w002806, cl,
    R.w502780 R.w214124 R.w778853 R.w468464 R.w441309 co w161593 (R.w082748 R.w778853 cl), R.w286417 R.w214124 (R.w769078 R.w214124), R.w308390 R.w725849 R.w214124 R.w778853 R.w468464 R.w441309, R.w725849⟩

theorem w220152.v080706 (R : w220152) (o : w240972) (a : ℕ) (ha : 0 < a) : w675311.w023567 a 0 := by
  intro N n d J _
  have c : v285448 := o.tov426013.tow623878.tov285448
  have w579066 := R.w492572 c
  have w187560 := R.w926680 c
  have w372568 := R.w044419 c w187560 (R.w632733 c w187560)
  have w : w192960 := ⟨o, R.w352017 c w579066, w187560, R.w569026 c w579066 w187560, R.w632733 c w187560, R.w882381 c w579066, w372568, R.w759631 c w187560, R.w590009 o,
    R.w311204 o (R.w590009 o) (R.w916073 o) (R.w824680 o) (R.w882381 c w579066) (R.w447439 c w579066) w372568⟩
  obtain ⟨θ, hθ⟩ := R.w816114 w n N d a J
  obtain ⟨κ, hκ⟩ := R.w079599 w (R.w810565 w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.w108164 w n N d a J θ ha hθ⟩

end w675311.w776185
