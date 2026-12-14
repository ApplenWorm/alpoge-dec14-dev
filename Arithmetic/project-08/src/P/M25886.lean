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

def w694117 (k₀ : Tag R) (W : v501792 ρ.M A B) (W' : v501792 ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', w003027 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem w741103 (ρ : w256928 r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (w671802 ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : v501792 ρ.M A B} {W' : v501792 ρ'.M A' B'}

namespace w694117

theorem w825228 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : w694117 k₀ W W' ι S S') (h₀ : w694117 k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', w565975, rfl⟩ := h₀
  rw [W.w662584 ι _ _ h₁ h₂ h₃ h₄, W'.w662584 ι _ _ h₁' h₂' h₃' w565975,
    w003027.v557380 (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem v479243 {S S' T T'} (h : w694117 k₀ W W' ι S S') (h₀ : w694117 k₀ W W' ι T T') : w694117 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', w565975, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.w922302 ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' w565975, W'.w922302 ι _ _ h₁' h₂' h₃' w565975⟩

theorem v467638 {S S' T T'} (h : w694117 k₀ W W' ι S S') (h₀ : w694117 k₀ W W' ι T T') : w694117 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', w565975, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.w639203 ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.w639203 ι _ _ h₁' h₂' h₃' w565975⟩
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

theorem map (t : Matrix κ ι ℚ) {S S'} (h : w694117 k₀ W W' ι S S') : w694117 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [w741103, w741103, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((v146988 t h₂).trans (w458927 t A)) (w671133 L.le),
    W.w517221 t X h₁ h₂⟩, le_sup_right, sup_le ((v146988 t h₂').trans (w458927 t A')) (w671133 L.le'),
    W'.w517221 t X' h₁' h₂'⟩

theorem w749128 : w694117 k₀ W W' Unit ⊤ ⊤ := by
  have hc := w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : w879198 C R} (σ : w256928 s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [w041185, inf_top_eq, v747052.Sub.v117787, w741103, w972527, e, w889764, w982551] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(w972527 B).le.trans L.le, (w972527 A).ge, (congrArg _ (w972527 A).symm).trans (W.w598100 _)⟩,
    (w972527 B').le.trans L.le', (w972527 A').ge, (congrArg _ (w972527 A').symm).trans (W'.w598100 _)⟩

theorem v906890 (ι : Type) [Fintype ι] : w694117 k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.w749128
  have e : ∀ (M : v747052.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (v750146.2 (v306500 _).ge)
  rwa [e, e] at h

theorem v882612 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, w694117 k₀ W W' ι (S j) (S' j)) : w694117 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.v906890 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).v479243 ih

theorem w270753 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, w694117 k₀ W W' Unit (U i) (U' i)) : w694117 k₀ W W' μ (w270753 q U) (w270753 q U') :=
  L.v882612 univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : w694117 k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.w270753 (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.w749128
  rwa [w889764, w889764, w982551, w982551, w594939, w594939] at h

theorem v663963 (t : Matrix κ ι ℚ) {T T'} (h : w694117 k₀ W W' κ T T') : w694117 k₀ W W' ι (T.v663963 t) (T'.v663963 t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.w662584 ι _ _ (w671133 L.le) le_rfl h₁ h₂, e]; exact W.N.w644840 le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.w662584 ι _ _ (w671133 L.le') le_rfl h₁' h₂', e']; exact W'.N.w644840 le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', w565975, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (v750146.1 ((w458927 t B).trans h₃)), inf_le_left, W.w652082 t Y h₃ h₄⟩,
    le_inf h₁' (v750146.1 ((w458927 t B').trans h₃')), inf_le_left, W'.w652082 t Y' h₃' w565975⟩

theorem v905779 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, w694117 k₀ W W' ι (S j) (S' j)) : w694117 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).v467638 ih

theorem w581994 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, w694117 k₀ W W' Unit (K k) (K' k)) : w694117 k₀ W W' μ (w581994 p K) (w581994 p K') :=
  L.v905779 univ fun k => L.v663963 _ (h k)

theorem w668941 {S S' T T'} (hS : w694117 k₀ W W' ι S S') (hT : w694117 k₀ W W' κ T T') :
    w694117 k₀ W W' (ι × κ) (S.w668941 T) (S'.w668941 T') := by
  rw [w018384, w018384]
  exact (L.v905779 univ fun _ => L.v663963 _ hS).v467638 (L.v905779 univ fun _ => L.v663963 _ hT)

theorem w825228 {S S'} (h : w694117 k₀ W W' ι S S') : w322504.w553964 S = w322504.w553964 S' := by
  rw [w322504.w553964, w322504.w553964, h.w825228 L.hN (L.v906890 ι)]

theorem v487102 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', w694117 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : v776857 𝒰 ι S) :
    ∃ S', w694117 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = v174784.w270753 q U') ∨ ∃ p, S' = v174784.w581994 p U') := by
  obtain ⟨κ, _, U, hU, w365541⟩ := w673323 hS
  have : ∀ k, ∃ U', w694117 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.w749128, ht⟩
    · exact ⟨⊥, h ▸ L.v906890 Unit, hb⟩
  choose U' hU' hQ using this
  rcases w365541 with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.w270753 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.w581994 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end w502244

theorem w443997 (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.v036057 k₀ γ c b ∧ ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.w048140 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.w048140 k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem w502244.v036057 {γ : ℝ → C} {c : ℝ} (L : w502244 ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    w694117 k₀ W W' Unit (W.read Unit (ρ.v036057 k₀ γ c b)) (W'.read Unit (ρ'.v036057 k₀ γ c b)) := by
  refine ⟨_, _, ρ.w741517 ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [w972527]
  · rw [L.hB]; exact (w443997 ρ k₀ γ c b).1
  · rw [L.hA]; exact (w443997 ρ k₀ γ c b).2
  · rw [L.hB']; exact (w443997 ρ' k₀ γ c b).1
  · rw [L.hA']; exact (w443997 ρ' k₀ γ c b).2

end w357961.v174784.w807322
