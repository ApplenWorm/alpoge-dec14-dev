import P.M57581

noncomputable section

namespace w439130.w034418.w733592

open w902588 v581810 Height w647378 IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def w564392 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, v778588 (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * v778588 D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, v778588 D (fun l => ∑ m, a l m • e m) = a.det • v778588 D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → v778588 D' (j ∘ e) = j (v778588 D e)

def w609869 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), w041631 k e W → w041631 k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ v778588 D e' = c • v778588 D e

def w358012 : Prop := w843312 fun k F _ _ _ _ X => ∀ (y : w877358 k F) (z : F), y.v121985 z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.v121985 (e l)) →
    v778588 ((z / X.D z) • X.D) e ≠ 0 ∧ y.v121985 (v778588 ((z / X.D z) • X.D) e) = ∑ l, y.v121985 (e l)

def w164732 : Prop := w843312 fun k F _ _ _ _ X => 2 ≤ w236986 k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  w041631 k e (X.R n 0) → r = (2 * n - 1) * (w236986 k F - 1) ∧ v778588 X.D e ≠ 0 ∧ v778588 X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : w877358 k F, y.v121985 (v778588 X.D e) + wt n r * X.K y ≤ r * w236986 k F

def w329431 : Prop := w843312 fun k F _ _ _ _ X => 2 ≤ w236986 k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (w156835 X n).Finite ∧ m ≤ (w156835 X n).ncard

def w586386 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [w030724 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  w856400 i j → ∃ π u, w502244 X X' i j π u

def w848827 : Prop := w562264 fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ w236986 k F → ∀ n : ℕ, 2 ≤ n →
  w156835 X' n = π '' w156835 X n

def w995776 : Prop := w562264 fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, v629579 X' (π '' S) = i '' v629579 X S

def w967760 : Prop := w843312 fun k F _ _ _ _ X => ∀ S : Set (w877358 k F), S.Finite → (v629579 X S).Finite

def w563839 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (v778588 C.X.D e) ≤ w907786 Ω (C.ν n b) e

def w738796 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, w103443 C y h → w929671 C.X c y s → (2 * w236986 Ω F - 2) * w525959 (C.ν c) s + h ≤ c * C.w488808

def w141489 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ w156835 C.X n,
  ∀ h, w103443 C y h → h ≤ wt n ((2 * n - 1) * (w236986 Ω F - 1)) * C.w488808

def w292717 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (w877358 Ω F)),
  (∀ y ∈ T, ∀ h, w103443 C y h → h ≤ η) → -(3 * T.card * η) ≤ v201174 C 3 (w715738 T)

def w142955 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (w877358 Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, w103443 C y h → h ≤ η) → ∀ c ∈ v629579 C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def w970621 : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def w722909 : Prop := w843312 fun k F _ _ _ _ X => ∀ S : Set (w877358 k F), 6 * w236986 k F < S.ncard →
  Submodule.span k (w199536 X S) = X.R 3 0

def w941028 : Prop := w843312 fun k F _ _ _ _ X => 2 ≤ w236986 k F → ∀ S : Set (w877358 k F),
  200 * w236986 k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : v211053 k F) (Y : Finset (w877358 k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.v957260 ≤ (6 * w236986 k F : ℕ) ∧ 4 * (6 * w236986 k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ w169090 k E ∧ ∀ y ∈ Y, y.val u ∈ v629579 X S

def w430879 : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [w030724 k F] (E : v211053 k F) (e : ℕ) (Y : Finset (w877358 k F)) (u v : F), 0 < e → 0 ≤ E →
  E.v957260 ≤ e → 4 * e ^ 2 < Y.card → u ∈ w169090 k E → v ∈ w169090 k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [w030724 k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → w925072 k₀ k F

def v983226 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (w925072 k₀ k F → w647378.Flat F d)

def v414455 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), w856400 i.toRingHom j → w856400 e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (w817327 k Ω F) c

def v827334 : Prop := w843312 fun k F _ _ _ _ X => 2 ≤ w236986 k F → ∃ n : ℕ, 2 ≤ n ∧ (w156835 X n).Finite ∧
  (v629579 X (w156835 X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    v629579 X (w156835 X n) ⊆ Set.range (algebraMap k₀ k) → w925072 k₀ k F

def w498357 : Prop := w564392
def w467903 : Prop := w564392 → w609869
def w803579 : Prop := w834556 → w358012
def w630632 : Prop := w834556 → w564392 → w609869 → w358012 → w164732
def w364090 : Prop := w834556 → w609869 → w164732 → w329431
def w656385 : Prop := w834556 → w586386
def w774433 : Prop := w834556 → w564392 → w609869 → w164732 → w848827
def w574613 : Prop := w834556 → w995776
def w820956 : Prop := w834556 → w967760
def w246516 : Prop := w834556 → w564392 → w563839
def w735205 : Prop := w834556 → w738796
def w671365 : Prop := w834556 → w164732 → w563839 → w738796 → w141489
def w133617 : Prop := w834556 → w292717
def w604482 : Prop := w834556 → w292717 → w142955
def w079633 : Prop := w834556 → w970621
def w974085 : Prop := w834556 → w722909
def w947228 : Prop := w834556 → w722909 → w941028
def w335094 : Prop := w834556 → w430879
def w990386 : Prop := Sub
def w297157 : Prop := w834556 → v983226
def w656768 : Prop := v414455
def w377635 : Prop := w329431 → w967760 → w941028 → w430879 → Sub → v827334
def w987206 : Prop := w834556 → v827334 → v983226 → w586386 → w848827 → w995776 → w141489 → w142955 →
  w970621 → w524132
def w631774 : Prop := w834556 → v827334 → v414455 → w586386 → w848827 → w995776 → v633830

end w439130.w034418.w733592
