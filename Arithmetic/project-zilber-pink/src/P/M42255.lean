import P.M74800
import P.M91164

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273 w175273.w892357 MvPolynomial
open w399838 (w524132 A w265480 w733626)
open w056784 (w992178)
open w299695 (w981314 w042895)
open w810138.F (w357546)

section
variable {g r j : ℕ} {B : w892357 g} {B' : w892357 (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def w283160 (p : Fin j → B.P r) : B'.P (r * j) := (w228282.w018871.w283160 j fun i => (p i).1, w399838.U.w283160 e fun i => (p i).2)
def w807418 (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ w059429 M {p i}) ∧ w283160 e p ∈ W}
def w803383 (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, w668408 l (w283160 e p) ∧ v460018 l (w283160 e p) ⊆ Set.range (w283160 e) ∧ Z = w807418 e M (v460018 l (w283160 e p))
def w188694 (p : Fin j → B.P r) : Set (Fin j → B.P r) := w807418 e M (v460018 (w240665 ⊥ (w283160 e p)) (w283160 e p))
end
def w170348 (Q : ∀ (g r j : ℕ) (B : w892357 g) (B' : w892357 (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, w399838.U.w353565 e → Q g r j B B' e
structure w779333 {g : ℕ} (B : w892357 g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) : Prop where
  w499190 : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, w228282.w767388 g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, w810138.F.v827334 (B.X r) (w228768 (w228282.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w810138.w478944 (w228768 (w228282.co M) θ x) (w228768 (w228282.co M) θ z) ↔ z ∈ w059429 M {x}
  alg : ∀ (l : B.L r) x, w496948 l x → w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) ∧
    w810138.F.dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) = w457948 l x
def w995626 : Prop := ∀ g, w810138.w143928 fun M => 3 ∣ M → ∀ r (B : w892357 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → w779333 B r M θ
def w860035 : Prop := ∀ g M, w056784.v080436 7 g M → ∀ r (B : w892357 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → w779333 B r M θ
def w554999 : Prop := w170348 fun g r j B B' e => Function.Injective (w283160 (r := r) e) ∧ (∀ p, w283160 e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, w668408 k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (w283160 (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, w496948 l (w283160 e p) → ∃ k, w496948 k (p i) ∧ v460018 k (p i) = {z | w283160 e (Function.update p i z) ∈ v460018 l (w283160 e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), w496948 l x → (∀ i, p i ∈ v460018 l x) →
    w457948 (w240665 ⊥ (w283160 e p)) (w283160 e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, w457948 (l ⊓ w240665 ⊥ (p i)) (p i)
def w329198 : Prop := w170348 fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  w779333 B r M θ → w779333 B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, w228768 (w228282.co M) θ (p i) (c i)
  (∀ Z, w810138.F.v556251 X (w357546 Θ) Z → w810138.F.v556251 (B'.X _) (w357546 (w228768 (w228282.co M') θ')) (w059429 M' (w283160 e '' Z))) ∧
  ∀ W ⊆ w059429 M' (w283160 e '' X), w810138.F.w989219 (B'.X _) (w357546 (w228768 (w228282.co M') θ')) W → w810138.F.w989219 X (w357546 Θ) (w807418 e M W) ∧
    w810138.F.dim X (w357546 Θ) (w807418 e M W) = w810138.F.dim (B'.X _) (w357546 (w228768 (w228282.co M') θ')) W
def w895279 : Prop := w170348 fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  w779333 B r M θ → w779333 B' (r * j) M' θ' → w353565 (B.X r) (w228768 (w228282.co M) θ) (w060384 M ⊥) (w930344 M ⊥) j ((g + r) ^ 2 + B.E.n) (w803383 e M) (w188694 e M) ∧
  ∀ Z W, w810138.F.v556251 (Set.univ.pi fun _ => B.X r) (w357546 fun p (c : Fin j → _) => ∏ i, w228768 (w228282.co M) θ (p i) (c i)) Z →
    w810138.F.w061664 (Set.univ.pi fun _ => B.X r) (w357546 fun p (c : Fin j → _) => ∏ i, w228768 (w228282.co M) θ (p i) (c i)) (w803383 e M) Z W →
      ∃ W', w810138.F.w061664 (B'.X _) (w357546 (w228768 (w228282.co M') θ')) (w060384 M' ⊥) (w059429 M' (w283160 e '' Z)) W' ∧ W = w807418 e M W'
def w803394 : Prop := w432984 → w436873 → w554999 → w329198 → w895279
def w602596 (S : w911996) : Prop := ∀ g r M (B : w892357 g), w779333 B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ w212946 (B.X r) (w228768 (w228282.co M) ((S.C B.D).θ M)) (w060384 M ⊥) c
def w641683 : Prop := w995626 → w895279 → w369628 → w980537 → ∀ S, w200147 S → w602596 S

def w095298 (Q : ∀ (n : ℕ) (D : w194980 n) (μ₀ : w295602 n ℂ) (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) (_ : v200799 D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (w473129 n) → Prop) : Prop :=
  w625077 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, w779333 B r M θ → e.v854328 M Γ → Q n D μ₀ g r B 𝔲 e M _ (w228768 (w228282.co M) θ) Γ
def w656798 : Prop := w095298 fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), w524132 b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → w497490 e Θ M Γ c → w212946 (B.X r) Θ (w060384 M ⊥) c' → w931419 D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def w058488 : Prop := w095298 fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ w497490 e Θ M Γ c
def w901557 : Prop := w006228 → w420961 → w993993 → w995626 → w656798 → w950072 → w058488 → ∀ S, w602596 S → w324661
def w319300 : Prop := w860035 → w656798 → w950072 → w228282.w018871.w216983 → ∀ F, w265480 F → (∀ R, w524132 R → F R ≤ ack 10 R) → w802169 F → w975890 F → w160279 F → w392218
end w837530
