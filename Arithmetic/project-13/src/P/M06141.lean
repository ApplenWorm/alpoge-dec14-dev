import P.M47063
import P.M89925
import P.M72764
import P.M60053

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

section w674746
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → v608917 p)

def w801477 : w667447 ι V → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .t z T θ => (w084218 dep _ (y z) (w502878 T) (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype
  | .c ω γ => (w240864 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype

def w938566 : w689164 (w667447 ι V) → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .atom a => w801477 p dep N y a
  | .sup x x' => w938566 x ⊓ w938566 x'
  | .inf x x' => w938566 x ⊔ w938566 x'

def w953118 (x x' : w689164 (w667447 ι V)) : ℝ :=
  ((Module.finrank (w080701.w702044 p) (w938566 p dep N y x') : ℝ) -
    Module.finrank (w080701.w702044 p) (w938566 p dep N y x ⊓ w938566 p dep N y x' : Submodule _ _)) /
    Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)

def w612697 (w : w689164 (w667447 ι V)) (Q : v129527 (w080701.w702044 p) dep) : Prop :=
  ∃ h : Q ∈ w722469 p dep (w080701.w702044 p) N, (⟨Q, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w938566 p dep N y w
end w674746

def w345619 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (v608917 p)) :
    w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def w704587 (n : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → v608917 p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : v608917 p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : v608917 p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : v608917 p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : v608917 p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def w197712 (n : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (v : w996845 ι s (w067630 ι n s k)) : w534253 ι κ Unit s → v608917 p :=
  w300491.v254319 (fun l => n - w198376 ι κ Unit n s l) (w704587 (s := s) (k := k) n z ρ pl v)
end values

section w686176
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def w825281 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def w180196 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end w686176

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w852828 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (x x' x'' : w689164 (w667447 ι V)),
  x.eval (v753862 p dep N y) = (w938566 p dep N y x).dualAnnihilator ∧
  w957111 p dep N y x x' = w953118 p dep N y x x' ∧
  0 ≤ w957111 p dep N y x x' ∧ w957111 p dep N y x x' ≤ 1 ∧
  (w938566 p dep N y x' ≤ w938566 p dep N y x → w957111 p dep N y x x' = 0) ∧
  w957111 p dep N y x x'' ≤ w957111 p dep N y x x' + w957111 p dep N y x' x'' ∧
  w957111 p dep N y x (x' ⊓ x'') ≤ w957111 p dep N y x x' + w957111 p dep N y x x'' ∧
  w957111 p dep N y (x ⊔ x') x'' ≤ w957111 p dep N y x x'' + w957111 p dep N y x' x''

def w777653 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (v : V) (θ : ℝ) (x' : w689164 (w667447 ι V)) (F : v129527 (w080701.w702044 p) dep),
  ev (w080701.w702044 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N), ∃ h : F * G ∈ w722469 p dep (w080701.w702044 p) N,
      (⟨F * G, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w938566 p dep N y x') →
  (Module.finrank (w080701.w702044 p) (w240864 p dep (w080701.w702044 p) 1 (θ * N)) : ℝ) /
      Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) ≤
    w957111 p dep N y (.atom (.t v Finset.univ θ)) x'

def w609834 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → v608917 p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  w084218 dep (w080701.w702044 p) y (w502878 T) θ ≤ w084218 dep (w080701.w702044 p) y' (w502878 T') θ

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w599863 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → v602423 (κ := κ) (φ := Unit) (s := s) p n (w199037 p _ _ (X (pl j))) ∈
      w271546 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 k) ∧
  ∀ B : v174850 (fun _ : κ => n), v602423 (κ := κ) (φ := Unit) (s := s) p n
      (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) ∈
    w271546 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 (k * v957260 p 1 B)

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w293600 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (v608917 p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 (w080701.w702044 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ w271546 p dep (w080701.w702044 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ w084218 dep (w080701.w702044 p)
          (w300491.v254319 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : v608917 p)) (Ξ l))
              (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → v608917 p,
        Q ∈ w084218 dep (w080701.w702044 p) (w300491.v254319 (fun l => n - dep l) fun l => eval z (Ξ l))
            (w502878 T) θ'

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)
open v896959

def w631810 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        w837088 k Q J ρ →
  w168457 (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def w473054 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* v608917 p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → v608917 p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : v608917 p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : v608917 p) ^ w180196 (s := s) (k := k) n e pl v l *
      w197712 (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := w080701.w702044 p)))^[n - w198376 ι κ Unit n s l]
        (σ (w825281 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

namespace w852828

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem w130148 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem w713599 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem w280260 (A B : Submodule K W) : 0 ≤ w850890 A B := by
  have := w713599 (le_sup_right : B ≤ A ⊔ B)
  unfold w357961.w560388.w850890; linarith

theorem w918521 (A B : Submodule K W) : w850890 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold w357961.w560388.w850890; linarith

omit [FiniteDimensional K W] in
theorem w502497 {A B : Submodule K W} (h : A ≤ B) : w850890 A B = 0 := by
  unfold w357961.w560388.w850890; rw [sup_eq_right.2 h, sub_self]

theorem w376595 (A B C : Submodule K W) : w850890 A C ≤ w850890 A B + w850890 B C := by
  have h1 := w130148 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    w713599 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    w713599 (le_inf le_sup_right le_sup_left)
  unfold w357961.w560388.w850890; linarith

theorem w103545 (A B C : Submodule K W) : w850890 A (B ⊓ C) ≤ w850890 A B + w850890 A C := by
  have h1 := w130148 (A ⊔ B) (A ⊔ C)
  have h2 := w130148 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    w713599 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    w713599 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold w357961.w560388.w850890; linarith

theorem w740919 (A A' C : Submodule K W) : w850890 (A ⊔ A') C ≤ w850890 A C + w850890 A' C := by
  have h1 := w130148 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    w713599 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    w713599 (le_inf le_sup_right le_sup_right)
  unfold w357961.w560388.w850890; linarith

theorem w381168 (A A' : Submodule K W) :
    w850890 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have w791086 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have w376330 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold w357961.w560388.w850890
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem w925501 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem w357948 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem w325486 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (x : w689164 (w667447 ι V)) :
    x.eval (v753862 p dep N y) = (w938566 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y) =
      (w938566 p dep N y x ⊓ w938566 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊓ x'.eval (v753862 p dep N y) =
      (w938566 p dep N y x ⊔ w938566 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end w852828

open w852828 in
theorem w390481 : w852828 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : w689164 (w667447 ι V), w.eval (v753862 p dep N y) =
      (w938566 p dep N y w).dualAnnihilator :=
    w325486 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold w957111 w953118; rw [he, he, w381168]
  · exact div_nonneg (w280260 _ _) hd
  · exact w357948 (w918521 _ _) hd
  · intro h
    unfold w957111
    rw [he, he, w502497 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold w957111; exact w925501 (w376595 _ _ _) hd
  · unfold w957111
    exact w925501 (by
      show w850890 _ (x'.eval (v753862 p dep N y) ⊓ x''.eval (v753862 p dep N y)) ≤ _
      exact w103545 _ _ _) hd
  · unfold w957111
    exact w925501 (by
      show w850890 (x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y)) _ ≤ _
      exact w740919 _ _ _) hd

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

namespace w777653
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → v608917 p}

omit [Fintype ι] in
theorem w261734 (x : w689164 (w667447 ι V)) :
    x.eval (v753862 p dep N y) ≤ (w938566 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y) ≤
      (w938566 p dep N y x ⊓ w938566 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊓ x'.eval (v753862 p dep N y) ≤
      (w938566 p dep N y x ⊔ w938566 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem w171752 (x : w689164 (w667447 ι V)) :
    (w938566 p dep N y x).map (w722469 p dep (w080701.w702044 p) N).subtype ≤
      w749805 p dep (w080701.w702044 p) N (x.eval (v753862 p dep N y)) := by
  have h := w742792.1 (w261734 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (w938566 p dep N y x).dualAnnihilator =
      w181772 p dep (w080701.w702044 p) N ((w938566 p dep N y x).map
              (w722469 p dep (w080701.w702044 p) N).subtype) := by
    rw [w181772, Submodule.comap_map_eq_of_injective (w722469 p dep (w080701.w702044 p) N).injective_subtype]
  rw [e, w073237]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem w485895 (v : V) (θ : ℝ) :
    (w689164.atom (w667447.t v Finset.univ θ) : w689164 (w667447 ι V)).eval (v753862 p dep N y) =
      w181772 p dep (w080701.w702044 p) N (w084218 dep (w080701.w702044 p) (y v) (w502878 Finset.univ) (θ * N)) :=
  rfl

end w777653

open w777653 in
theorem w265611 : w777653 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N),
      F * Q ∈ w749805 p dep (w080701.w702044 p) N (x'.eval (v753862 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (w722469 p dep (w080701.w702044 p) N).subtype) hA
    exact w171752 x' hm
  have key := w911132 (N := N) (b := x'.eval (v753862 p dep N y)) (θ := θ * N) hF hb
  rw [← w485895 (N := N) (y := y) v θ] at key
  rw [w957111]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w439130.w906888.v285448

end

end
