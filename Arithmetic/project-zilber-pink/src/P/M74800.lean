import P.M26472
import P.M32708
import P.M26497
import P.M76958
import P.M28939

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273 w175273.w892357 MvPolynomial
open w399838 (w524132 A w265480 w886645 w733626 v023688 w123946 w436018 w671894 w224615 w599178 w102596 w583508)
open w056784 (w574571 w294455 v996760 w992178 w185028 w059079)
open w299695 (w981314 w042895)
open w810138 (w478944)
open w810138.F (w357546 v383889 v089376)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852)

section
variable (S : w014075)
def w915899 (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ w123946 b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ w671894 b fun x : S.κ → ℂ => ∃ p ∈ S.X, w478944 (S.θ p) x
def w283858 {S S' : w014075} (R : S.v667774 S') (b : ℕ) : Prop :=
  w671894 b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ w478944 (S.θ p) z.1 ∧ w478944 (S'.θ p') z.2
def w335149 (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), w294455 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ v996760 S.X S.θ 𝒢 a, w574571 a d H → w574571 (Sum.elim a (w022064 (S.θ p))) d t → ¬ v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 a) p → Q μ a d H p
def w065884 (R c : ℕ) : Prop := w335149 S R fun _ a d H p => w574571 (Sum.elim a (w022064 (S.θ p))) d ((d + H + 2) ^ c)
def w837616 (R c : ℕ) : Prop := w335149 S R fun _ a d H p => w574571 (Sum.elim a (w022064 (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ v089376 S.X S.θ σ p p' ∧ S.Id c p'
def w517395 (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), w574571 (w022064 (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.w632472 (S.sp p) N
def w943397 (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → w981314 S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.w632472 (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, w478944 (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, v383889 S.X S.θ S.sp V p
def w969794 (c : ℕ) : Prop := S.w632472 S.X c ∧ ∀ N, {Z | S.w060384 Z ∧ S.w632472 Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.w060384 Z → S.w632472 Z N → w992178 S.θ (S.w293545 Z) ((N + 2) ^ c) Z
def w941935 (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → w014075) (w287700 : ∀ j, S.v667774 (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ w915899 (S' j) (z j) ∧ w283858 (w287700 j) (z j) ∧ (∀ R' ≥ z j, w837616 (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (w287700 j).R p p' ∧ (S' j).sd p' + (w287700 j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, w123946 (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → v089376 S.X S.θ σ p p₁ → v089376 (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def v441779 : Prop := ∀ F S R, w265480 F → w524132 R → w915899 S R → w941935 S F R → w065884 S R (v023688 (w733626 F) R)
def w848255 : Prop := ∀ F S R c, w265480 F → w524132 R → R ≤ c → w915899 S R → w065884 S R c → w517395 S c → (∀ R' ≥ R, w943397 S R' (F R')) →
  w185028 S.X S.θ S.sp S.w632472 R (w733626 F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (w060384 : Set P → Prop)
def w923175 (ω : ℕ) (V : Set P) : Prop := {W | w810138.F.w061664 X (w357546 θ) w060384 V W}.Finite ∧ {W | w810138.F.w061664 X (w357546 θ) w060384 V W}.ncard ≤ ω ∧
  ∀ W, w810138.F.w061664 X (w357546 θ) w060384 V W → w992178 θ (w810138.F.dim X (w357546 θ) W) ω W
def w387379 (f : ℕ → ℕ) : Prop := ∀ d V, w810138.F.w989219 X (w357546 θ) V → w992178 θ (w810138.F.dim X (w357546 θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  w042895 Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, w810138.F.w989219 X (w357546 θ) W → W ⊆ V →
    w810138.F.w316019 X (w357546 θ) w060384 W < w810138.F.w316019 X (w357546 θ) w060384 V → ∀ p ∈ W, eval (θ p) Θ = 0
def w212946 (c : ℕ → ℕ) : Prop := ∀ δ V, w981314 X θ Set.univ δ V → w923175 X θ w060384 (c δ) V
structure w353565 (w930344 : Set P → Prop) (j s : ℕ) (w203621 : Set (Fin j → P) → Prop) (w609610 : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, w203621 Z → w810138.F.w989219 (Set.univ.pi fun _ => X) (w357546 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  w361913 : {Z | w203621 Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | w203621 Z ∧ p ∈ Z} (w609610 p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), w930344 Y → (∀ i, w060384 (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | w060384 T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ w478944 (θ (p i)) (θ (p' i))) ∧ (w810138.F.dim (Set.univ.pi fun _ => X)
      (w357546 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (w609610 p') : ℤ) ≤ s + ∑ i, ((w810138.F.dim X (w357546 θ) (Z i) : ℤ) +
        w810138.F.dim X (w357546 θ) Y - w810138.F.dim X (w357546 θ) T)
  low : ∀ V Y (p : Fin j → P), w810138.F.w989219 X (w357546 θ) V → IsLeast {Y | w930344 Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ w609610 p → j * w810138.F.dim X (w357546 θ) Y ≤ w810138.F.dim (Set.univ.pi fun _ => X)
      (w357546 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (w609610 p)
end
def w980537 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 w060384 b f, w810138.F.v827334 X θ 𝒯 → w810138.F.w755641 X (w357546 θ) w060384 → w524132 b →
  Fintype.card κ ≤ b → w992178 θ (w810138.F.dim X (w357546 θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → w387379 X θ w060384 f →
    w212946 X θ w060384 fun δ => f^[3 * b + 9] (δ + b)
def w369628 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 w060384 w930344 b (c : ℕ → ℕ), w810138.F.v827334 X θ 𝒯 → w810138.F.w755641 X (w357546 θ) w060384 →
  w810138.F.w755641 X (w357546 θ) w930344 → (∀ Z, w060384 Z → w930344 Z) → w524132 b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ w203621 w609610, w353565 X θ w060384 w930344 j b w203621 w609610 ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), w294455 R 𝒢 → w923175 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) w203621 (c R)
      (v996760 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → w387379 X θ w060384 fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : w911996)
def w753068 {g : ℕ} (B : w892357 g) (R : ℕ) : Prop := w224615 B.D R ∧ w224615 B.w878712 R ∧ w224615 B.E R ∧ ∀ i, w599178 R (B.ρ (Pi.single i 1))
def w863139 {g M : ℕ} (a : w529675 g M) (R : ℕ) : Prop := w056784.w323743 a.𝒟 R ∧ w753068 a.B R
def w662836 (k : ℕ) (Q : ∀ g M (a : w529675 g M), w417289 S a → ℕ → Prop) : Prop := ∀ g M, w056784.v080436 k g M → ∀ a f R, w863139 a R → Q g M a f R
def w999565 : Prop := ∀ g M, w056784.v080436 9 g M → ∀ a : w529675 g M, ∃ f : w417289 S a, ∀ R, w863139 a R → w915899 f.v657442 (F R)
def w665131 : Prop := ∀ g (D : w063846) R, g ≤ R → w224615 D R → ∃ B : w892357 g, B.D = D ∧ w753068 B (F R)
def w928044 : Prop := w662836 S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (w228282.w247873 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, w042895 Set.univ R (f k)) →
  (∀ p ∈ T, w056784.w334230 p.1 ∧ w583508 a.B.D R p.2 ∧ w668408 (l p) p ∧ w117227 (l p) N ∧ ∀ k, eval (w228768 (w228282.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, w676963 β' ∧ β' 0 = p ∧ p ∈ v460018 (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (w228768 (w228282.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, w496948 k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ v460018 k p) → w810138.w890648 (1 + w457948 (k ⊓ l p') p) fun t => v811181 (β' t)
def w033789 : Prop := w662836 S 7 fun _ _ a f R => w943397 f.v657442 R (F R) ∧ ∀ e V, 0 < e → e ≤ R → w981314 f.v657442.X f.v657442.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.v657442.sd p = k ∧ w228282.w642562.w775760 a.𝔲 N s.1 p.1 ∧ w219439 a.B.E N (a.B.v687841 p) (a.B.v687841 s)) →
    (∀ p ∈ T, ∀ q ∈ T, w478944 (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, v383889 f.v657442.X f.v657442.θ f.v657442.sp V p
def w455825 : Prop := w662836 S 7 fun _ _ _ f R => w969794 f.v657442 (F R)
def w943260 : Prop := w662836 S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, w668408 l x → w117227 l R →
  w671894 (F R) fun z : w228282.w247873 g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ w059429 M (v460018 l x), w478944 (w228768 (w228282.co M) ((S.C a.B.D).θ M) p) z
def w510712 : Prop := w662836 S 8 fun _ _ a f R => w671894 (F R) fun z : (f.v657442.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, w478944 (a.θ S p) z.1 ∧
  w478944 ((S.C a.B.E).θ 3 (a.B.v687841 p)) z.2
def w269973 : Prop := ∀ D R, w224615 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : w870640) [NumberField k] ξ, w830832 (S.C D) y k ξ → (S.C D).w231743 k y' →
  H.v721114 D y (A ^ F R) ∨ w654877 k (fun O => H.w839332 (S.C D) y O ∨
    (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y')) O ∧ y' ∉ w581521.w059429 (D.w499190 3) {y})) (ht ξ / A + A ^ F R)
def w493620 : Prop := ∀ D R, w224615 D R → ∀ y (k : w870640) [NumberField k] ξ (t : ℝ), w830832 (S.C D) y k ξ →
  w654877 k (H.w839332 (S.C D) y) t → ht ξ ≤ F R * (w909225 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def w882008 : Prop := ∀ D R, w224615 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : w870640) [NumberField k₀] [NumberField k],
  (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → w219439 D (A ^ F R) y y' ∨
    w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def w196864 : Prop := ∀ F S, w886645 F → w399838.w451509 F S → w269973 F S → w493620 F S → w399838.w527224 (w733626 F) S
def w721227 : Prop := w662836 S 8 fun _ _ _ f R => w837616 f.v657442 R (F R)
def w052837 : Prop := w662836 S 8 fun _ _ _ f R => w517395 f.v657442 (F R)
def w651851 : Prop := w662836 S 9 fun _ _ _ f R => w941935 f.v657442 F (F R)
def w133879 : Prop := w662836 S 9 fun _ _ _ f R => w059079 f.v657442.X f.v657442.θ f.v657442.w060384 f.v657442.w632472 R (F R)
def w216983 : Prop := w662836 S 9 fun _ _ a f R => a.𝔲 = ⊥ → w212946 f.v657442.X f.v657442.θ f.v657442.w060384 fun δ => F (δ + R)
def w992993 : Prop := w981113 S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ w212946 (B.X r) θ (w060384 M 𝔲) c

section
variable {n g r : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
def w350125 (R : ℕ) : Prop := v721114 D R ∧ g + r ≤ R ∧ w753068 B R ∧ w599178 R e.α ∧ (∀ i, w599178 R (e.ρ (Pi.single i 1))) ∧ w228282.w591806 𝔲 R
def w497490 {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (w473129 n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, v468098 D.v906890 μ₀ Γ δ V → w981314 (B.X r) θ Set.univ (c δ) (w059429 M (e.σ '' V))) ∧
  ∀ Z, w981314 (B.X r) θ Set.univ δ Z → v468098 D.v906890 μ₀ Γ (c δ) {μ ∈ v202846 D μ₀ | e.σ μ ∈ Z}
end
def w656155 : Prop := w139441 fun _ D μ₀ => ∀ R, w524132 R → v721114 D R → ∃ (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) (e : v200799 D μ₀ r B 𝔲), w350125 e (F R)
def w975890 : Prop := w625077 fun _ D μ₀ _ _ _ _ e => ∀ R, w350125 e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.v854328 M Γ ∧ v185394 D μ₀ Γ (F (R + M))
def w724384 : Prop := w625077 fun _ _ _ g _ B _ e => ∀ R M Γ, w350125 e R → w056784.v080436 9 g M → M ≤ R → e.v854328 M Γ →
  w497490 e (w228768 (w228282.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def w053418 : Prop := w625077 fun _ _ _ _ _ B _ e => w810138.w143928 fun M => 3 ∣ M → ∀ Γ, e.v854328 M Γ → ∃ c, Monotone c ∧
  w497490 e (w228768 (w228282.co M) ((S.C B.D).θ M)) M Γ c
def w404137 : Prop := w139441 fun _ D μ₀ => ∀ Γ C, w175273.v724242 D μ₀ Γ → w931419 D.v906890 μ₀ Γ C → w931419 D μ₀ Γ C
def w950072 : Prop := w139441 fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), w524132 R → v721114 D R → v185394 D μ₀ Λ R → v185394 D μ₀ Γ R → Monotone C →
  w931419 D μ₀ Λ C → w931419 D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def w424917 : Prop := w404137 → w950072 → ∀ F S, w886645 F → (∀ R, w524132 R → F R ≤ ack 21 R) → w999565 F S → w656155 F → w975890 F → w724384 F S → w216983 F S → w237394
def w802169 : Prop := w139441 fun _ D μ₀ => ∀ R, w524132 R → v721114 D R →
  (∀ x ∈ w779923 D.L D.w ℚ 0, (∀ v ∈ w779923 D.L D.w ℚ 1 ∪ w779923 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) (e : v200799 D μ₀ r B 𝔲), B.D.n = 0 ∧ w350125 e (F R)
def w160279 : Prop := w625077 fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, w350125 e R → w056784.v080436 9 g M → M ≤ R → e.v854328 M Γ →
  w497490 e (fun x => w228282.co M x.1) M Γ fun δ => F (δ + R)
def w736289 : Prop := w404137 → w950072 → ∀ F, w265480 F → (∀ R, w524132 R → F R ≤ ack 10 R) → w802169 F → w975890 F → w160279 F → w392218
def w099475 : Prop := w404137 → w950072 → ∀ S, w053418 S → w992993 S → w324661
end w837530
