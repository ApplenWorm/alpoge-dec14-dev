module
public import P.M95510
public import P.M56185
public import P.M14197
public import P.M67832

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
def w102800 (P : Nat.Primes) : 𝓞 L → w637941 P :=
  if hP : P ∈ w.w467740 then w.ι P hP else fun _ => 0

end w178017

structure w064777 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (w858857 v).det = 1
  w560302 : Pairwise fun v v' : Fin k => w858857 v 0 0 * w858857 v' 0 1 ≠ w858857 v 0 1 * w858857 v' 0 0
  w671160 : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn
  w685644 : (k : ℝ) * t₀ = lam
  w780036 : Fin k → w142571 v642603
  w491632 : Fin k → w142571 v642603
  plus : ∀ v, (w780036 v).v818032 ∧ (w491632 v).v818032
  w847700 : ∀ v, w225675 (w.W.F (w780036 v)) ≤ σ ∧ w225675 (w.W.F (w491632 v)) ≤ σ
  read : ∀ v, w858857 v 0 1 ≠ 0

namespace w064777
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : w064777 w Hn t₀ lam σ)

open Classical in
def v272779 (P : Nat.Primes) (v : Fin D.k) : OnePoint (w637941 P) :=
  if w.w102800 P (D.w858857 v 0 0) = 0 then OnePoint.infty
  else ((-(w.w102800 P (D.w858857 v 0 1)) / w.w102800 P (D.w858857 v 0 0) : w637941 P) : OnePoint (w637941 P))

def w767388 (P : Nat.Primes) : Prop :=
  Function.Injective (D.v272779 P) ∧ ∀ v, D.v272779 P v ≠ ((0 : w637941 P) : OnePoint (w637941 P))

open Classical in
def w747386 (P : Nat.Primes) (W : w058570 (w637941 P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • w926984 (P : ℕ) (Finset.univ.image (D.v272779 P))
    (fun x => if h : ∃ v, D.v272779 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.w780036 h.choose)) ⊞₂ W.F (D.w491632 h.choose)) else 0)
    ((0 : w637941 P) : OnePoint (w637941 P))

end w064777

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
def w874342 (ω : v052466) (S : ℝ) (n : ℕ) (V : Fin 2 → w131897 → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, w849085 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → w064777 w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).w767388 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V ∧
        (∑ θ, if (D θ).w767388 P then
            dist ((D θ).w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] E))
              (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] E)
          else 0) / Fintype.card Θ ≤ o

def w620358 (ω : v052466) (S G : ℝ) (n : ℕ) (V : Fin 2 → w131897 → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), w849085 n a → w849085 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.w463243 ω S n (fun _ => ![a, c]) V B e →
      w.w463243 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def w990484 (ω : v052466) (S G : ℝ) (n : ℕ) (V : Fin 2 → w131897 → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), w849085 n a → w849085 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.w463243 ω S n (fun _ => ![a, c]) V B e →
      w.v753664 ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def w428852 (ω : v052466) (S : ℝ) (n : ℕ) (V : Fin 2 → w131897 → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : w131897 → w778835 w.D q, w369767 U ∧ V 0 = w.w623945 β U) ∧
    (∃ g : w328301, w205776 g (V 0) = (fun o => V 0 o + V 1 o) ∧ w205776 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V ∧
      Indep (E 1) (v908891 (V 0) (E 0))

end w178017

end w883580.Field.v690086
