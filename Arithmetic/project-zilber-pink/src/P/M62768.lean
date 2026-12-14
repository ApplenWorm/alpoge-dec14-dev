module
public import P.M18545
public import P.M23833
public import P.M68621
public import P.M51206
public import P.M73080
public import P.M13953
public import P.M25480
public import P.M68071
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w656129
variable (D : w656129 w c c₁ k κ w255117 w875734) {X : κ × Fin D.N → w131897 → w778835 w.D w875734}

open Classical in
theorem w727739 (hX : w369767 fun o i => X i o) {w989778 w201393 ŷ w421579 : w.W.M.F} {w223361 : Type} [Fintype w223361] {Z : w131897 → w223361}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat w989778 R B) (w310462 : w.IsRat w201393 R B) (w767853 : w.w664959 (D.ν X) w989778 ≤ U₁) (w109544 : w.w664959 (D.ν X) w201393 ≤ U₂)
    (w143579 : dist w989778 (w.v377735 (fun i : κ × Fin D.N => D.w412579 i.1) (fun i o => w035907 (w255117 i.1) (X i o))) ≤ E)
    (w600512 : dist w201393 (w.v377735 (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.v090508 (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.v090508 (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) R B₁ δ)
    (w512847 : w369767 fun o => ((fun i => X i o), Z o))
    (w490945 : w521195 ŷ ∧ ŷ.v463997 = 0 ∧ v050344 (fun o i => X i o) ŷ) (w636585 : dist (D.w233982 X) ŷ ≤ E₀)
    (hS : w521195 w421579 ∧ w421579.v463997 = 0 ∧ v050344 Z w421579)
    (w873088 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.w809109 * R * Real.log (100 * R / δ)) ∧
      w748083 S₁ ∧ dist S₁ w421579 ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ w748083 f ∧ dist f (ρ.toNNReal • D.w335949 X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.v485645 p).b (ŷ ⊞₂ w421579) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.w130799 i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.w454187.T)
    (hip : w530770 (ŷ ⊞₂ w421579) (D.w335949 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1)) +
      Fintype.card κ * D.N / D.w454187.T)
    (w254702 : w225675 (ŷ ⊞₂ w421579) ^ 2 ≤ D.w454187.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (w169478 : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (w160990 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.w809109 * R * Real.log (100 * R / δ)
    let w731930 := w.w606687 (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.w809109 * R * Real.log (100 * R / δ) + 30 * δ * w731930 +
      ∑ p ∈ D.Ps, w.w866283 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.w454187.T) +
      ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * (Fintype.card κ * D.N / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ))) +
      100 * w.w809109 ^ 3 * R' * Real.log (100 * w.w809109 * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.w809109 * (2 * E + 30 * δ + E₀ + κ') * w731930 := by
  dsimp only
  have w168011 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have w067157 : Indep (fun o (i : κ × Fin D.N) => X i o) Z := w369767.v255836 w512847
  have w436234 : (w851296 w.W fun o (i : κ × Fin D.N) => w625435 (w255117 i.1) (D.v' i.1) (X i o)).v463997 = 0 :=
    (w.W.w292090 (w437213 (w168011.comp fun x (i : κ × Fin D.N) => w625435 (w255117 i.1) (D.v' i.1) (x i)))).1
  have w518929 : (w851296 w.W fun o (i : κ × Fin D.N) => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)).v463997 = 0 :=
    (w.W.w292090 (w437213 (w168011.comp fun x (i : κ × Fin D.N) => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (x i)))).1
  obtain ⟨y, hyR, w590547, hyU⟩ := w456370.v908000 w (D.ν X) hyA w310462 w767853 w109544 w143579 w600512 w436234 w518929 hΦ₁ hΦ₂ hR hδ hδ1
  have w904691 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.w233982 X) ≤ 2 * E + 30 * δ := w590547
    linarith [dist_triangle y (D.w233982 X) ŷ]
  have w916902 : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have w463900 : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.w809109 * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.w809109 * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) w916902) (by linarith : (0:ℝ) ≤ R)) w463900
      exact this
    linarith
  have hwt : ∀ p : v921748 L, 0 ≤ w.w866283 p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.w751549.le (by linarith [D.sc.w487912])) D.w232772
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := w137198 _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.v485645 p).v885041 (D.w637167 X p) := fun p hp =>
    w768452 _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.w637167 X p = D.a₂.toNNReal • D.w335949 X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.w810595 hp
    simp only [w656129.w637167, if_neg hp']
  obtain ⟨hF0, w804405, w102697⟩ := D.w651084 hX
  have hyf : w748083 y := Ext.w152852.w590214 hyR.fin
  have key := w456370.w242183 w.tov166225 w.w949725 w168011 w067157.2.1 w067157 (D.ν X) D.w810595 hsupp (D.w637167 X) hn
    (fun p _ => ⟨D.w493771 hX p, D.w745098 hX p, D.w403290 hX p⟩) hP₂ hF0 w804405 w102697 le_rfl hyR hyf w904691
    w490945.1 w490945.2.1 w490945.2.2 hyU hS.1 hS.2.1 hS.2.2 w873088 hFa (by linarith) hB' hB₂ (by linarith) hκ w169478
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.w866283 p * (w.v485645 p).b (ŷ ⊞₂ w421579) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.w866283 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.w130799 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * (w530770 (ŷ ⊞₂ w421579) (D.w335949 X) + w225675 (ŷ ⊞₂ w421579) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1)) +
        Fintype.card κ * D.N / D.w454187.T) + D.w454187.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right w254702 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.w303885 hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ i : κ × Fin D.N, D.w392112 i.1 p * Real.log (Nat.card (D.w130799 i.1)) =
      ∑ p ∈ D.Ps, w.w866283 p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.w130799 i.1)) +
      ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1))) := by
    rw [Finset.sum_union D.w810595]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [w656129.w392112, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.w810595 hp
      simp only [w656129.w392112, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.w866283 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.w130799 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T) =
      ∑ p ∈ D.Ps, w.w866283 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.w454187.T) +
      ∑ p ∈ D.Ps, w.w866283 p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.w130799 i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have w911673 : ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1)) +
        Fintype.card κ * D.N / D.w454187.T) + D.w454187.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * (Fintype.card κ * D.N / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, w911673]

end w656129
end w883580.Field.v690086
