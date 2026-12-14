module

public import P.M58584

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w303464
open v747052 v747052.Sub

section prod
variable {I : Type} {M : I → v747052.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w258168 (S : ∀ i, (M i).Sub ι) : (v747052.v361912 M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem w417984 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (w258168 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem w321243 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => v089970 (∀ i, (M i).W) t x k i) = v089970 (M i).W t fun k => x k i := by
  funext k
  simp [w830422]

theorem w224075 : w258168 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => v860310.2 (funext₂ fun k i => congrFun (v860310.1 ((w417984 _ x).1 hx i)) k)

theorem w000424 : w258168 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (w417984 _ x).2 fun _ => v900321 _

theorem w559341 (S T : ∀ i, (M i).Sub ι) : w258168 (fun i => S i ⊓ T i) = w258168 S ⊓ w258168 T :=
  w998530 fun x => (w417984 _ x).trans <|
    forall_and.trans (and_congr (w417984 S x).symm (w417984 T x).symm)

theorem w811026 (S T : ∀ i, (M i).Sub ι) : w258168 (fun i => S i ⊔ T i) = w258168 S ⊔ w258168 T := by
  refine w998530 fun x => (w417984 _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ v041526.symm)
  · choose y hy z hz e using fun i => v041526.1 (h i)
    exact ⟨fun k i => y i k, (w417984 _ _).2 hy, fun k i => z i k, (w417984 _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact v041526.2 ⟨_, (w417984 _ _).1 hy i, _, (w417984 _ _).1 hz i, rfl⟩

theorem w568441 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    w258168 (fun i => (S i).map t) = (w258168 S).map t := by
  refine w998530 fun x => (w417984 _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => v501117.1 (h i)
    exact ⟨fun k i => y i k, (w417984 _ _).2 hy,
      funext₂ fun k i => congrFun ((w321243 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (w417984 _ _).1 hy i, (w321243 t y i).symm⟩

theorem w909713 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    w258168 (fun i => (S i).v663963 t) = (w258168 S).v663963 t :=
  w998530 fun x => (w417984 _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [w321243 t x i]; exact v205885) (w417984 S (v089970 _ t x)).symm

theorem w693197 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    w258168 (fun i => w270753 q fun j => U j i) = w270753 q fun j => w258168 (U j) := by
  classical
  unfold w270753
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact w224075
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [w811026, ih]
    exact congrArg (· ⊔ _) (w568441 _ _)

theorem w436502 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    w258168 (fun i => w581994 p fun j => K j i) = w581994 p fun j => w258168 (K j) := by
  classical
  unfold w581994
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact w000424
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [w559341, ih]
    exact congrArg (· ⊓ _) (w909713 _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R)

theorem w591804 {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → w924590.{0} ℚ) (U : C → ∀ i, (M i).tov747052.Sub Unit) (K : R → ∀ i, (M i).tov747052.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (w270753 q fun j => U (a j) i) (w581994 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (w256928 r) := by
  obtain ⟨N, φ, -, hφ⟩ := w322504.w415393 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (w258168 S)) (φ.app ι (w258168 T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (w417984 S) (w417984 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (w258168 (U a)), fun b => φ.app Unit (w258168 (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).w644840)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).w644840)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [w693197, w436502, w517547, w843690] at this

def v926054 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem w760919 (h : ∀ (s : Finset C) (t : Finset R), Nonempty (w256928 (r.pull (v926054 s) (v926054 t)))) :
    Nonempty (w256928 r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, w256928 (r.pull (v926054 i.1) (v926054 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine w591804 r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.tow924590)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).w994005 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).w438100 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end w357961.v174784.w303464
