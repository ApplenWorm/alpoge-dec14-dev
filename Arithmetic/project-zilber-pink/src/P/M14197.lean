module
public import P.M51577
public import P.M56185
public import P.M67832

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

structure w064777 (A : v746865) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (w858857 v).det = 1
  w560302 : Pairwise fun v v' : Fin k => w858857 v 0 0 * w858857 v' 0 1 ≠ w858857 v 0 1 * w858857 v' 0 0
  sup_le : ∀ v, v232916 (w858857 v) ≤ Hn
  w685644 : (k : ℝ) * t₀ = lam
  w780036 : Fin k → w142571 v642603
  w491632 : Fin k → w142571 v642603
  plus : ∀ v, (w780036 v).v818032 ∧ (w491632 v).v818032
  w847700 : ∀ v, w225675 (A.F (w780036 v)) ≤ σ ∧ w225675 (A.F (w491632 v)) ≤ σ
  read : ∀ v, w858857 v 0 1 ≠ 0

namespace w064777
variable {A : v746865} {Hn : ℕ} {t₀ lam σ : ℝ} (D : w064777 A Hn t₀ lam σ)

open Classical in
def v272779 (P : Nat.Primes) (v : Fin D.k) : OnePoint (w637941 P) :=
  if ((D.w858857 v 0 0 : ℤ) : w637941 P) = 0 then OnePoint.infty
  else ((-((D.w858857 v 0 1 : ℤ) : w637941 P) / ((D.w858857 v 0 0 : ℤ) : w637941 P) : w637941 P) : OnePoint (w637941 P))

def w767388 (P : Nat.Primes) : Prop :=
  Function.Injective (D.v272779 P) ∧ ∀ v, D.v272779 P v ≠ ((0 : w637941 P) : OnePoint (w637941 P))

open Classical in
def w747386 (P : Nat.Primes) (W : w058570 (w637941 P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • w926984 (P : ℕ) (Finset.univ.image (D.v272779 P))
    (fun x => if h : ∃ v, D.v272779 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.w780036 h.choose)) ⊞₂ W.F (D.w491632 h.choose)) else 0)
    ((0 : w637941 P) : OnePoint (w637941 P))

end w064777

def w321511 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (w825613.w321511 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def w136937 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (w825613.w136937 e (fun j => (om j μ : ℝ)) i).toNNReal

def v384309 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (w825613.v384309 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def v872073 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (w825613.v872073 (γ μ) e N i).toNNReal

open Classical in
def w874342 (w : w178017) (ω : v052466) (S : ℝ) (n : ℕ) (V : Fin 2 → w131897 → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, w849085 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → w064777 w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).w767388 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V ∧
        (∑ θ, if (D θ).w767388 P then
            dist ((D θ).w747386 P (w.A.res P) (w.v896483 P n ![om, om] E)) (w.v896483 P n ![w321511 γ e om, w136937 e om] E)
          else 0) / Fintype.card Θ ≤ o

def w620358 (w : w178017) (ω : v052466) (S G : ℝ) (n : ℕ) (V : Fin 2 → w131897 → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), w849085 n a → w849085 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.w463243 ω S n (fun _ => ![a, c]) V B e →
      w.w463243 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def w990484 (w : w178017) (ω : v052466) (S G : ℝ) (n : ℕ) (V : Fin 2 → w131897 → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), w849085 n a → w849085 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.w463243 ω S n (fun _ => ![a, c]) V B e →
      w.v753664 ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def w428852 (ω : v052466) (S : ℝ) (n : ℕ) (V : Fin 2 → w131897 → ℤ) (q : ℕ) [NeZero q] (w357067 : ℕ) : Prop :=
  (∃ U : w131897 → ZMod q, w369767 U ∧ V 0 = w136914 U) ∧
    (∃ g : w328301, w205776 g (V 0) = (fun o => V 0 o + (w357067 : ℤ) * V 1 o) ∧ w205776 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ w357067 ∧
      ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V ∧ Indep (E 1) (v908891 (V 0) (E 0))

end w883580
