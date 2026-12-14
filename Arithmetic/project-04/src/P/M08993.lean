module
public import P.M06749

@[expose] public section

namespace w439130.w611278.v160468

structure w194980 (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  w539188 : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  w195292 : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  w360106 : ι → Subalgebra B S
  w667821 : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  w020495 : ∀ c, pole c ∈ w667821 c
  w714603 : pole origin = 1
  w851562 : ∀ c, ∀ v ∈ w360106 c, red v ∈ w667821 c
  w132310 : ∀ c c', w667821 c ≤ overlap c c'
  w688714 : ∀ c c', w667821 c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ w360106 c, IsUnit τ ∧ τ * v ∈ w360106 c
  w732714 : ∀ c c', ∀ v ∈ w360106 c, ∃ τ ∈ w360106 c', τ * v ∈ w360106 c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (w360106 c)
  w452204 : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  w056959 : ∀ a v, field a (red v) = red (w452204 a v)
  w995902 : ∀ a c, ∀ z ∈ w667821 c, field a z ∈ w667821 c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, w452204 a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ w360106 c ∧ v i ∈ w360106 c) ∧
    ∀ b, ∑ i, u i * w452204 b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ w667821 c

namespace w194980

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def v124024 (𝒟 : w194980 g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.w667821 c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.w667821 c).smul_mem (hz c) r

def w382262 (𝒟 : w194980 g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.v124024 n'

theorem w796442 (𝒟 : w194980 g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.w667821 c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.w667821 c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.w020495 c) j) (sub_mem
    (mul_mem (𝒟.w020495 c) (𝒟.w995902 a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.w995902 a c _ (𝒟.w020495 c))))

def v690442 (𝒟 : w194980 g n n' ι B S R K) : 𝒟.v124024 n →ₗ[R] 𝒟.w382262 where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.w796442 a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure w076961 (p : ℕ) (𝒟 : w194980 g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  w710936 : w221475 p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  w321705 : ∀ c, ∀ v ∈ 𝒟.w360106 c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.w667821 c

def w026080 (p : ℕ) (𝒟 : w194980 g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.w382262) :
    Prop :=
  ∃ δ' : S → K, 𝒟.w076961 p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure w556910 (𝒟 : w194980 g n n' ι B S R K) (w767104 : w194980 g n n' ι B' S' R' K') where
  w830426 : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  w333324 : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (w830426 r)
  w934828 : ∀ c, ∀ z ∈ 𝒟.w667821 c, onFun z ∈ w767104.w667821 c
  w560113 : ∀ c, onFun (𝒟.pole c) = w767104.pole c
  w162249 : ∀ b z, w767104.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure w374186 (𝒟 : w194980 g n n' ι B S R K) (w767104 : w194980 g n n' ι B' S' R' K')
    extends 𝒟.w556910 w767104 where
  onBase : B →+* B'
  w582446 : S →+* S'
  w938420 : ∀ b, w582446 (algebraMap B S b) = algebraMap B' S' (onBase b)
  w891717 : ∀ v, w767104.red (w582446 v) = onFun (𝒟.red v)
  w321831 : ∀ c, ∀ v ∈ 𝒟.w360106 c, w582446 v ∈ w767104.w360106 c

def w556910.v419109 (𝒟 : w194980 g n n' ι B S R K) : 𝒟.w556910 𝒟 where
  w830426 := .id _
  onFun := .id _
  matrix := 1
  w333324 _ := rfl
  w934828 _ _ h := h
  w560113 _ := rfl
  w162249 b z := by simp [Matrix.one_apply]

structure v700250 (𝒟 : w194980 g n n' ι B S R K) where
  w187836 : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ w187836 d, algebraMap B S b ∈ degree d
  w606037 : AddSubgroup.closure (⋃ d, w187836 d) = ⊤
  w526588 : AddSubgroup.closure (⋃ d, degree d) = ⊤
  w821762 : ∀ c, ∀ v ∈ 𝒟.w360106 c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.w360106 c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ w005195 : S →+* V, ∀ d, ∀ v ∈ degree d, w005195 v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : w194980 g n n' ι B S R K} {w767104 : w194980 g n n' ι B' S' R' K'}

theorem w556910.w624573 (φ : 𝒟.w556910 w767104) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.v124024 m) : φ.onFun z ∈ w767104.v124024 m := fun c => by
  rw [← φ.w560113, ← map_pow, ← map_mul]; exact φ.w934828 c _ (hz c)

def w556910.push (φ : 𝒟.w556910 w767104) (ω : 𝒟.w382262) : w767104.w382262 :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.w624573 (ω.2 a trivial))⟩

@[simp] theorem w556910.w786458 (ω : 𝒟.w382262) : (w556910.v419109 𝒟).push ω = ω := by
  ext b; simp [w556910.push, w556910.v419109, Matrix.one_apply]

theorem w556910.w356212 (φ : 𝒟.w556910 w767104) (z : 𝒟.v124024 n) :
    φ.push (𝒟.v690442 z) = w767104.v690442 ⟨φ.onFun z, φ.w624573 z.2⟩ := by
  ext b; exact (φ.w162249 b z).symm

def w556910.w026080 (p : ℕ) (φ : 𝒟.w556910 w767104) (ε' : R') (δ' : B → R')
    (w778160 : Fin g → w767104.w382262) : Prop :=
  ∃ η : S → K', w221475 p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.w360106 c, w767104.pole c ^ n * η v ∈ w767104.w667821 c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * w767104.field b (φ.onFun (𝒟.red v)) +
      w767104.field b (η v) = ∑ a, w767104.field a (φ.onFun (𝒟.red v)) ^ p * (w778160 a : Fin g → K') b

theorem w026080.v419109 {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.w382262}
    (h : 𝒟.w026080 p ε δ ϖ) : (w556910.v419109 𝒟).w026080 p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.w710936, hη.map_algebraMap, hη.w321705, e⟩

theorem w026080.v663963 {p : ℕ} {ε' : R'} {δ' : B' → R'} {w778160 : Fin g → w767104.w382262}
    (h : w767104.w026080 p ε' δ' w778160) (φ : 𝒟.w374186 w767104) :
    φ.tow556910.w026080 p ε' (fun b => δ' (φ.onBase b)) w778160 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.w582446 v), ?_, fun b => ?_,
    fun c v w573381 => hη.w321705 c _ (φ.w321831 c v w573381), fun v b => ?_⟩
  · have := hη.w710936.comp φ.w582446
    rwa [show w767104.red.comp φ.w582446 = φ.onFun.comp 𝒟.red from RingHom.ext φ.w891717] at this
  · simp only [φ.w938420, hη.map_algebraMap]
  · simpa only [φ.w891717] using e (φ.w582446 v) b

theorem w374186.w159740 (φ : 𝒟.w374186 w767104) (b : B) :
    w767104.base (φ.onBase b) = φ.w830426 (𝒟.base b) :=
  w767104.injective <| by
    rw [← w767104.w539188, ← φ.w938420, φ.w891717, 𝒟.w539188,
      φ.w333324]

structure w428298 (𝒟 : w194980 g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.v124024 n
  form : L → 𝒟.w382262 →ₗ[R] R

namespace w428298

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.w428298 J L)

def v157218 (y : R →+* A) (ω : 𝒟.w382262) : L → A := fun l => y (μ.form l ω)

def w774583 (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.v157218 y (𝒟.v690442 (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) : MvPolynomial σ R :=
  μ.w774583 MvPolynomial.C β γ fun a => μ.v157218 MvPolynomial.C (w287526 a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.v157218 MvPolynomial.C (ϖ s a)

def v265048 [Fintype L] : Prop := ∃ ω : L → 𝒟.w382262, ∀ η, η = ∑ l, μ.form l η • ω l

def v414766 (μ' : w767104.w428298 J L) (φ : 𝒟.w556910 w767104) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.w830426 (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem w963521 {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.w774583 y β γ u) = μ.w774583 (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [w774583, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem w160236 [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ w287526 ϖ) =
      μ.w774583 y β γ fun a => μ.v157218 y (w287526 a) + ∑ s, t s • μ.v157218 y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, w963521, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [v157218]

end w428298

end w194980

structure w114334 (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  w384447 : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace w114334

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def w293335 (p : ℕ) (F : w114334 O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def w900221 (p : ℕ) (F : w114334 O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.w293335 p π i b

end w114334

def w194980.w909234 (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : w194980 g n n' ι B S R K) {f : σ → B} {W : B} (F : w114334 ℤ f W) (δ : B → R)
    (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) : Prop :=
  𝒟.w026080 p (𝒟.base W ^ p) (F.w900221 p 𝒟.base δ) w287526 ∧
    ∀ i, 𝒟.w026080 p 0 (F.w293335 p 𝒟.base i) (ϖ i)

end w439130.w611278.v160468
