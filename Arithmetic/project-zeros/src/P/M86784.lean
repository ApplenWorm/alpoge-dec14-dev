module

public import P.M62123
public import P.M85602

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w221997
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w370716 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, w778835 D (q i)) :
    ∀ i, w778835 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def w481794 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, w778835 D (q i)) :
    ∀ i, w778835 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def w693369 (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, w778835 D (q i)) ≃ (∀ i, w778835 D (q i)) where
  toFun := w370716 S q
  invFun := w481794 S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [w370716, w481794, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [w370716, w481794, hk]

theorem w346714 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → w354910 L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (hF : ∀ i, E.w323743 m (a i) (q i))
    (hU : E.w295295 X) : w703576.w517465 Finset.univ fun i => E.ℛ.w293067 (a i) (q i) (X i) := by
  have := E.w.w175832
  obtain ⟨w969483, w418712⟩ := (w834876 (E := fun i => X i)).1 hU
  have hN : ∀ i, w521195 (E.ℛ.w293067 (a i) (q i) (X i)) ∧ v050344 (X i) (E.ℛ.w293067 (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.w252960 _ (w302271.w990789 E (hF i)) (hF i).2.2.2.2 (w969483 i),
      E.ℛ.fix _ (w302271.w990789 E (hF i)) (hF i).2.2.2.2 (w969483 i)⟩
  let Z : ν → w131897 → (Σ i, w778835 E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, v050344 (Z i) (E.ℛ.w293067 (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have w520289 : w380137 fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => w418712.1 i.1, fun cc => ?_⟩
    have h1 := w418712.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => v780494 fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have w512847 : w380137 fun i : (Finset.univ : Finset ν) => Z i :=
    w883580.w908958 w520289 (fun α x => (⟨α.1, x⟩ : Σ i, w778835 E.w.D (q i)))
  exact w703576.w526740 w512847 (fun i _ => ⟨(hN i).1, hfix i⟩)

end w920300.w541013.w221997

end
