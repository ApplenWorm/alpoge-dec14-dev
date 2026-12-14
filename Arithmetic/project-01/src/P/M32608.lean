import P.M69038
import P.M25323

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
section w395860
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] (p : ℕ) (y : κ → R) (C : R →+ R) (Θ F : Submodule Ω R)
def w813283 : Prop := ∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • ∏ i, y i ^ (p - 1)) * h
def w446596 : Prop := (∀ g ∈ Θ, C g ∈ F) ∧ w813283 p y C Θ F
def v825352 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end w395860
def w309057 (P : ∀ (_ : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ],
    (τ → Ω) → (κ → R) → (τ ⊕ κ → Derivation k R R) → (R →+ R) → Prop) : Prop :=
  ∀ (p : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [CharP k p] [PerfectField k] t y D₀ D C, p.Prime → w196953 (k := k) t D₀ → w196953 (Sum.elim (algebraMap Ω R ∘ t) y) D →
    w033648 p (Sum.elim (algebraMap Ω R ∘ t) y) C → P p k Ω R τ κ t y D C
def w369628 : Prop := w309057 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N a m l j J d, w558391 Ω y (D <| .inr ·) x θ e N → a = Fintype.card κ + 2 → m = e * a + 1 →
  p = m * j + 1 → J + e * l = e * a * j + 1 → N ≤ J → 0 < J → l ≤ a * j → (∀ I : Option κ → Fin M, v778588 (D <| .inr ·) (x ∘ I) ≠ 0 → ∃ l', m * l + l' < p ∧ ∃ d' ∈ v657442 Ω x ^ l',
    ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (m * l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ I) P) →
  w813283 p y C (w467740 Ω (D <| .inr ·) x θ a 1 ^ J * span Ω {θ ^ (m * l) * d}) (w467740 Ω (D <| .inr ·) x θ a 1)
def w719271 : Prop := w309057 fun p _ Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ (E V : Submodule Ω R) K ρ J, V.FG → Module.finrank Ω V < ρ → ρ ≤ J → E ≤ V → v887503 (D <| .inl ·) V K ρ →
  (∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) → w813283 p y C (E ^ J * K 0) E → ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧
    w446596 p y C (F a ^ (J - n a) * K (n a)) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def w743359 : Prop := w309057 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ F : Submodule Ω R, (∀ g ∈ Θ, C g ∈ F) → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', w033648 p (Z t y ι) C' → (∀ g ∈ ∏ i, Θ.map (ι i).toLinearMap, C' g ∈ ∏ i, F.map (ι i).toLinearMap) ∧
    ∀ G : Submodule k L, w813283 p y C Θ F → span Ω G = ∏ i, Θ.map (ι i).toLinearMap → span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = ∏ i, F.map (ι i).toLinearMap
def w535948 (P : ∀ (_ : w696482 w687479) (L σ : Type) [Field L] [Algebra w687479 L] [w682062 w687479 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → ℕ → Submodule w687479 L → Submodule w687479 L → Prop) : Prop :=
  ∀ W, v035323 W → ∀ (L σ : Type) [Field L] [Algebra w687479 L] [w682062 w687479 L] [Fintype σ] [DecidableEq σ] z s r G H, 0 < s → G.FG → H.FG → P W L σ z s r G H
def w719631 : Prop := w535948 fun W L _ _ _ _ _ _ z s r G H => ∀ D, w387038 (k := w687479) z D → ∃ M : Submodule w687479 L, M.FG ∧ w740347.w821864.w767388 W z s G {r} (fun _ => H) M ∧
  (∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] [w682062 w687479 Ω] [Algebra Ω L] [IsScalarTower w687479 Ω L] (U : Submodule Ω L), U.FG → w740347.w821864.w767388 W z s G {r} (fun _ => H) U → (M : Set L) ⊆ U) ∧
  ∀ O, w927134 w687479 O → ∀ a, ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ G, w588642 D O (s * a) g γ) ∨ ((∀ g ∈ G, w588642 D O (s * a) g (O.valuation β ^ s)) ∧
    ∀ η ∈ H, w588642 D O (r * a + 1) η (O.valuation β ^ r)) → ∀ g ∈ M, w588642 D O (a + 1) g (O.valuation β)
def w411425 : Prop := w535948 fun W L _ _ _ _ _ _ u s r G H => ∀ (S : Type) [Field S] [Algebra w687479 S] [w682062 w687479 S] (O : ValuationSubring L) i (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule w687479 L),
  w220459 w687479 O u i → w369767 O (u i) → Function.Surjective φ → IsLocalHom φ → (∀ c : w687479, ∃ h, φ ⟨algebraMap w687479 L c, h⟩ = algebraMap w687479 S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) →
  M.FG → (∀ g ∈ G, g ∈ O) → (∀ g ∈ H ⊔ M, u i * g ∈ O) → w740347.w821864.w767388 W u s G {r} (fun _ => H) M →
    w740347.w821864.w767388 W w s (span w687479 (v825352 φ G)) {r} (fun _ => span w687479 (v825352 φ ((u i * ·) '' H))) (v825352 φ ((u i * ·) '' M))
def w868753 : Prop := ∀ W : w696482 w687479, v035323 W → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ w727035 → ∀ (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → w687479),
  (∀ a, ∀ᶠ p in U, w874281 (W w687479 p) (fun i => T p ⟨a, i⟩) = 1) → ∃ T' : (Σ a, Fin (n a)) → w687479, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] [w682062 w687479 Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap _ Ω ∘ T p)) < 1) → P.eval (algebraMap _ Ω ∘ T') = 0
def w350496 : Prop := w671555 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W : w696482 w687479, v035323 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤ ∧ (∀ g ∈ V, w161820 D m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule w687479 L, M.FG ∧
    (∀ g ∈ M, w767388 w687479 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in w727035, p % m = 1 → ∀ [w878349 (W Ω p) (W L p)] (T : Submodule (w452652 (W Ω p)) (w452652 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = w398963 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ w398963 (W L p) '' M}
def w342442 : Prop := w846000 → w931621 → w243048 → w896348 → w811516 → w870198 → w230445 → w383877 → w108477 → w859282 → w369628 → w719271 → w743359 → w719631 → w350496
def w175945 : Prop := w846000 → w931621 → w896348 → w868753 → w350496 → w459012
def w941574 : Prop := w896348 → w350496 → v959244 w687479
def w710748 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra w687479 Ω] [Algebra Ω L] [Algebra w687479 L] [IsScalarTower w687479 Ω L] [Algebra w687479 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S) (y' : κ → S) D Δ, v021549 w687479 L →
  IsTranscendenceBasis w687479 t → w220459 w687479 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : w687479, ∃ h, φ ⟨algebraMap w687479 L c, h⟩ = algebraMap w687479 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
  w387038 (k := Ω) y D → w387038 (k := adjoin w687479 (range s)) y' Δ → ∀ M (x : Fin M → L) (x' : Fin M → S) (ρ : S) a w c,
    (∀ h ∈ v657442 w687479 x' ^ (c + Fintype.card κ + 1), ρ * h ∈ v825352 φ {g | w161820 D w (fun O => ht x O ^ a) g}) →
    ∀ h ∈ w850611 w687479 (Δ ·) x' * v657442 w687479 x' ^ c, ρ * h ∈ v825352 φ {g | w161820 D (w + 1) (fun O => ht x O ^ a) g}
def w006954 : Prop := w846000 → w866873 → w951829 → w931621 → w243048 → w938007 → w719631 → w411425 → w710748
def w109474 : Prop := w846000 → w866873 → w931621 → w681056 → w710439 → w838171 → w811516 → w383877 → w710748 → w976268

theorem w847207 (w676138 : w846000) (w102785 : w866873) (w107538 : w951829) (w840570 : w931621) (rel : w243048) (w499190 : w681056) (w641148 : w710439) (sub : w456900) (w566004 : w164138) (w420115 : w969590) (w236196 : w838171) (w401430 : w357598) (pow : w896348)
    (cmp : w444992 → w720146) (w670872 : w720146 → w825979 → w994896) (model : w811516) (cert : w870198) (down : w141199) (init : w230445) (fin : w383877) (w102136 : w108477) (w446696 : w859282) (log : w938007) (w569651 : w937896)
    (w636031 : w066221) (add : w322361) (w190975 : w224932) (aut : w781405) (en : w793860) (w548667 : w553124) (w144029 : w974484) (key : w369628) (fix : w719271) (w715666 : w743359) (lim : w719631) (res : w411425) (w632206 : w868753)
    (w395834 : w342442) (w059037 : w175945) (wp : w941574) (step : w006954) (lift : w109474) : v868193 ∧ (w384032 → (w664009 → w384032 → w392738) → (w976268 → w328428) → w264092 → w212039 → w696546 → w008321 → w001650 →
      GT.v173904 → v690086) := by
  have w807418 := down model cert w676138 w641148 w566004 w420115
  have s := w395834 w676138 w840570 rel pow model cert init fin w102136 w446696 key fix w715666 lim
  have a := add w676138 sub w807418 (w569651 (wp pow s)) w636031
  have g := w670872 (cmp a) w807418
  have f := w548667 w676138 sub w807418 w401430 pow (cmp a) g (en w676138 w840570 rel pow w566004 w420115 w190975 aut (w059037 w676138 w840570 pow w632206 s))
  have l := lift w676138 w102785 w840570 w499190 w641148 w236196 model fin (step w676138 w102785 w107538 w840570 rel log lim res)
  refine ⟨⟨f, a, w144029 w102785 sub w807418 l⟩, fun w283160 w024099 w002935 w304660 comp w511153 w361913 hyp w556193 => ?_⟩
  have u := w304660 sub g (w024099 f w283160) (w002935 l)
  exact ⟨⟨f, a, w144029 w102785 sub w807418 l⟩, u, w511153 comp u, w361913 (w511153 comp u), hyp w556193 sub (w361913 (w511153 comp u))⟩
end w803620
