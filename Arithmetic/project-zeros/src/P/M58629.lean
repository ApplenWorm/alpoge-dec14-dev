module
public import P.M04780
public import P.M08298
public import P.M26956
public import P.M93831
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

variable {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)

theorem w876560 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    v527728 fun V : Box Q × Box N => w961946 V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // w961946 V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [w961946]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [w961946]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def w479061 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) : w889322 w (Box Q) :=
  v477383.v663963 (e.w381272 u) (e.w259327 u) (w889322.v361912 J)

def w828377 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : w889322 w (Box N) :=
  w889322.proj (v477383.w062687 1 Prod.fst (v477383.v663963 (fun V : Box Q × Box N => w961946 V.1 V.2) w876560
    (w479061 e J u)))

def w152899 (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def w249205 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, w081091 n (st α) (st α)

def w216725 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (w942090 n (st (e.up π)) - w942090 n (st (e.lo π)))

def w750798 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, w604244 n (st (e.up π))

def w849750 [Fintype Pl] [Fintype w776805] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, w604244 n (st (e.lo π)) + ∑ i, w604244 n (st (e (Sum.inr i)))

def w535324 (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def w716979 : Pl ⊕ w776805 → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def w938815 {N : σ → ℕ} (v : ℤ) (Z : w131897 → Box N) : w131897 → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.w381272 v (Z o) (e.up π)

def w201639 {N : σ → ℕ} (Z : w131897 → Box N) : w131897 → ∀ x, ZMod (N (w716979 e x)) := fun o x => Z o (w716979 e x)

end w920300.v307400
