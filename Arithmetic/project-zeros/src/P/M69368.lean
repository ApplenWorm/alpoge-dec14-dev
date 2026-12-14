module

public import P.M14708
import P.M64032

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal w357961.w286801
noncomputable section
namespace w357961.v174784.w229177
open v747052 v747052.Sub w286801 w256928
variable {C R : Type} [Preorder C] [Preorder R] {r r' : w141786 C R} {ρ : w256928 r}
  {ρ' : w256928 r'} {ι w568087 : Type} [Fintype ι] [Fintype w568087] {b₀ : w568087 → R}

private def w306038 (ρ : w256928 r) (ρ' : w256928 r') (b₀ : w568087 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | v645707 ρ ρ' b₀ p.1 p.2}

private theorem w766373 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : w961244.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem w976605 (L : M.tov747052.Sub κ) :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => p.1.map t ⊔ L :=
  w579395 (f := fun A (_ : M.tov747052.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.w650781 _ _ L).trans (M.w112482 t A A')).trans le_self_add
private theorem w740004 :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub κ => p.1 ⊓ p.2.v663963 t :=
  w579395 (f := fun A B => A ⊓ B.v663963 t) fun A A' B B' =>
    (M.w989939 _ _ _ _).trans (add_le_add le_rfl (M.w623030 t B B'))
end ops

private theorem v144617 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : w003027 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (w306038 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (v645707.mk (w897359.mk a b q p) m)
  | sup _ _ w615803 w941401 =>
    exact w766373 w615803 w941401 (· ⊔ ·) (· ⊔ ·) w286801.v088655 w286801.v088655
      fun p hp q hq => v645707.v479243 hp hq
  | inf _ _ w615803 w941401 =>
    exact w766373 w615803 w941401 (· ⊓ ·) (· ⊓ ·) w286801.v590385 w286801.v590385
      fun p hp q hq => v645707.v467638 hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact w766373 ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (w976605 t _) (w976605 t _)
      fun p hp _ _ => v645707.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ w615803 w941401 =>
    exact w766373 w615803 w941401 (fun X Y => X ⊓ Y.v663963 t) (fun X Y => X ⊓ Y.v663963 t)
      (w740004 t) (w740004 t)
      fun p hp q hq => v645707.v663963 (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((w286801.w373976.2 h₁).prodMk_nhds (w286801.w373976.2 h₂)) (Eventually.of_forall ih)

theorem w336662 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : w003027 ρ ρ' b₀ ι A A') (hB : w003027 ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (w306038 ρ ρ' b₀ ι ×ˢ w306038 ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => v645707.v557380 hN hx.1 hx.2) (isClosed_eq
      (w505688.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (w505688.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (v144617 hA) (v144617 hB)))

end w357961.v174784.w229177
