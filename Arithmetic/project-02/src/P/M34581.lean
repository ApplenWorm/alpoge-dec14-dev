module
public import P.M66245
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655.Field w439130.V.v878938 w439130.V.w874488
open Fintype (card)
variable (G : ℕ → ℕ)

def w338281 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, v992012 g (ρ i)) → (∀ k, v992012 g (p k) ∧ v992012 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w044721 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    S.w192684 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0) ∧ (∀ w, S.w105166 lead x v (b w) ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w313156.w485692 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def w768123 : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.w892719 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.w192684 lead x →
    (w536890 g fun t : S.v810589 lead => x (.inl t)) → S.w536890 (G g) x

def w335817 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.w892719 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, w313156.v721114 S.β n (S.ρ i)) → S.w074647 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def w184697 : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.w892719 lead → S.w074647 lead ε e C) → S.v475981 ε e C

def w682428 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ v992012 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ v992012 (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def w788424 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ v992012 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def w360299 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.w107538 j (P.x (T i)) = if i = j then 1 else 0

def w998252 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, w133511 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (w536890 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w626318 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : w874488.v748001 P m k f), f ≠ 0 → w260337 g P T → w360299 P T → w855163 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ w133511 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, w913216 g P.x (u a i)) ∧ (∀ a, P.w965591 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w621167 P fun b => z.val (P.x b)) w636813 w348315

def w557829 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : w874488.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w360299 P T → w260337 g P T → w855163 g 𝒞 →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w315431 : Prop := v665907.w472291 → ∀ G G', Lift G G' → w332159 G → w747220 G → w050735 G →
  w811703 G' (w300917 G')
def w703689 : Prop := ∀ G G', Lift G G' → w332159 G → w811703 G (w300917 G) → w338281 G'
def w093818 : Prop := ∀ G G', Lift G G' → w044721 G'
def w775391 : Prop := ∀ G G', Lift G G' → w768123 G'
def w065694 : Prop := w449102 → ∀ G G', Lift G G' → w338281 G → w044721 G →
  w768123 G → w335817 G'
def w787850 : Prop := w184697 → ∀ G G', Lift G G' → w335817 G → w313156.w299671 G' (w300917 G')
def w039142 : Prop := ∀ G G', Lift G G' → w338281 G → w302033 G' (w300917 G')
def w872573 : Prop := ∀ G G', Lift G G' → w302033 G (w300917 G) → w015560 G' G'
def w681193 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w682428 G'
def w856223 : Prop := ∀ G G', Lift G G' → w682428 G → w788424 G'
def w803928 : Prop := ∀ G G', Lift G G' → w788424 G → w313156.w299671 G (w300917 G) →
  w134627 G' (w300917 G')
def w724341 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w632519 G → w811703 G (w300917 G) →
  w998252 G'
def w805485 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w626318 G'
def w057562 : Prop := w739761 → w919304 → ∀ G G', Lift G G' → v074912.v602443 G → w659887 G →
  w626318 G → w998252 G → w557829 G'
def w851057 : Prop := w866641 → w850248.w469660 → ∀ G, w557829 G → w368785 G (w300917 G)

end w439130.V.w618655.w798481
