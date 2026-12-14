module

public import P.M36827

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub w256928

variable {C R : Type} {r r' : w879198 C R} {ρ : w256928 r} {ρ' : w256928 r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w694117 (k₀ : Tag R) (W : v501792 ρ.M A B) (W' : v501792 ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', w003027 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem w741103 (ρ : w256928 r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [w256928.low]

private theorem v260648 {M : w961244.{0} ℚ} {A B : M.tov747052.Sub Unit} (W : v501792 M A B) (hBA : B ≤ A)
    {Z : M.tov747052.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.w662584 ι _ _ (v747052.Sub.w671133 hBA) le_rfl hB hA, W.w598100, h]
    exact W.N.w644840 le_rfl

variable {W : v501792 ρ.M A B} {W' : v501792 ρ'.M A' B'}

namespace w694117

theorem w825228 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : w694117 k₀ W W' ι S S')
    (h₀ : w694117 k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.w662584 _ _ _ hB hA hC hD, W'.w662584 _ _ _ hB' hA' hC' hD',
    hX.v557380 (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem v479243 {S S' T T'} (h : w694117 k₀ W W' ι S S') (h₀ : w694117 k₀ W W' ι T T') :
    w694117 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.w922302 _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.w922302 _ _ _ hB' hA' hC' hD'⟩

theorem v467638 {S S' T T'} (h : w694117 k₀ W W' ι S S') (h₀ : w694117 k₀ W W' ι T T') :
    w694117 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.w639203 _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.w639203 _ _ _ hB' hA' hC' hD'⟩
end w694117

structure w502244 (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace w502244
variable {c₀ : Tag C} (L : w502244 c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : w694117 k₀ W W' ι S S') :
    w694117 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [w741103, w741103, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((v146988 t hA).trans (w458927 t A))
    (v747052.Sub.w671133 L.le), W.w517221 t X hB hA⟩, le_sup_right,
    sup_le ((v146988 t hA').trans (w458927 t A')) (v747052.Sub.w671133 L.le'),
    W'.w517221 t X' hB' hA'⟩

theorem w749128 : w694117 k₀ W W' Unit ⊤ ⊤ := by
  have e := w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [w041185, inf_top_eq, w889764, Function.comp_def, w982551, w972527,
    v747052.Sub.v117787, w741103] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.w598100 Unit
  have h' := W'.w598100 Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [w972527, L.le, L.le', le_rfl]

theorem v906890 (ι : Type) [Fintype ι] : w694117 k₀ W W' ι ⊥ ⊥ := by
  simpa only [w679744] using L.map (0 : Matrix ι Unit ℚ) L.w749128

theorem v882612 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, w694117 k₀ W W' ι (S j) (S' j)) : w694117 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.v906890 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).v479243 ih

theorem w270753 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, w694117 k₀ W W' Unit (U i) (U' i)) : w694117 k₀ W W' μ (w270753 q U) (w270753 q U') :=
  L.v882612 _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : w694117 k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [w889764, w982551, w594939] using L.w270753 (1 : Matrix ι ι ℚ) fun _ => L.w749128

theorem v663963 (t : Matrix κ ι ℚ) {T T'} (h : w694117 k₀ W W' κ T T') :
    w694117 k₀ W W' ι (T.v663963 t) (T'.v663963 t) := by
  obtain ⟨Z, Z', w512847, ⟨w892869, w155338, w641926⟩, w843007, w947322, w830709⟩ := L.top ι
  obtain rfl := v260648 W L.le w892869 w155338 w641926
  obtain rfl := v260648 W' L.le' w843007 w947322 w830709
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, w512847.comap t hY, ⟨le_inf w892869 (v750146.1 ((w458927 t B).trans hB)),
    inf_le_left, W.w652082 t Y hB hA⟩, le_inf w843007 (v750146.1
    ((w458927 t B').trans hB')), inf_le_left, W'.w652082 t Y' hB' hA'⟩

theorem v905779 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, w694117 k₀ W W' ι (S j) (S' j)) : w694117 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).v467638 ih

theorem w581994 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, w694117 k₀ W W' Unit (K k) (K' k)) : w694117 k₀ W W' μ (w581994 p K) (w581994 p K') :=
  L.v905779 _ fun k => L.v663963 _ (h k)

theorem w668941 {S S' T T'} (hS : w694117 k₀ W W' ι S S') (hT : w694117 k₀ W W' κ T T') :
    w694117 k₀ W W' (ι × κ) (S.w668941 T) (S'.w668941 T') := by
  rw [w018384, w018384]
  exact (L.v905779 _ fun _ => L.v663963 _ hS).v467638 (L.v905779 _ fun _ => L.v663963 _ hT)

theorem w825228 {S S'} (h : w694117 k₀ W W' ι S S') : w322504.w553964 S = w322504.w553964 S' := by
  rw [w322504.w553964, w322504.w553964, w694117.w825228 L.hN h (L.v906890 ι)]

theorem v487102 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', w694117 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : v776857 𝒰 ι S) :
    ∃ S', w694117 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = v174784.w270753 q U') ∨ ∃ p, S' = v174784.w581994 p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := w673323 hS
  have w312974 : ∀ k, ∃ U', w694117 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.w749128, ht⟩, ⟨⊥, by rw [h]; exact L.v906890 Unit, hb⟩]
  choose U' hU' hQ using w312974
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.w270753 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.w581994 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end w502244

theorem w443997 (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.v036057 k₀ γ c b ∧ ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := w048140 ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem w502244.v036057 {γ : ℝ → C} {c : ℝ} (L : w502244 ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    w694117 k₀ W W' Unit (W.read Unit (ρ.v036057 k₀ γ c b)) (W'.read Unit (ρ'.v036057 k₀ γ c b)) := by
  have h := w443997 ρ k₀ γ c b
  have h' := w443997 ρ' k₀ γ c b
  refine ⟨_, _, w741517 ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [w972527, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end w357961.v174784.w807322
