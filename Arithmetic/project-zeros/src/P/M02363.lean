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
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem w417984 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (w258168 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem w321243 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => v089970 (∀ i, (M i).W) t x k i) = v089970 (M i).W t fun k => x k i := by
  funext k; simp [v089970, Finset.sum_apply]

theorem w224075 : w258168 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  w998530 fun x => (w417984 _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem w000424 : w258168 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  w998530 fun x => (w417984 _ x).trans (by simp)

theorem w559341 (S T : ∀ i, (M i).Sub ι) :
    w258168 (fun i => S i ⊓ T i) = w258168 S ⊓ w258168 T :=
  w998530 fun x => (w417984 _ x).trans <| by
    simp [forall_and]; exact (and_congr (w417984 S x) (w417984 T x)).symm

theorem w811026 (S T : ∀ i, (M i).Sub ι) :
    w258168 (fun i => S i ⊔ T i) = w258168 S ⊔ w258168 T := by
  refine w998530 fun x => (w417984 _ x).trans ?_
  simp only [v836936, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (w417984 S _).2 hy, fun k i => z i k, (w417984 T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (w417984 S y).1 hy i, _, (w417984 T z).1 hz i, rfl⟩

theorem w568441 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    w258168 (fun i => (S i).map t) = (w258168 S).map t := by
  refine w998530 fun x => (w417984 _ x).trans ?_
  simp only [v279948, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (w417984 S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (w321243 t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (w417984 S y).1 hy i, (w321243 t y i).symm⟩

theorem w909713 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    w258168 (fun i => (S i).v663963 t) = (w258168 S).v663963 t :=
  w998530 fun x => (w417984 _ x).trans <| Iff.symm <| (w417984 S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => v089970 (v747052.v361912 M).W t x k i) = _ from w321243 t x i]; rfl

private theorem w745173 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    w258168 (fun i => s.sup fun j => F j i) = s.sup fun j => w258168 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact w224075
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [w811026, ih]

private theorem w534216 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    w258168 (fun i => s.inf fun j => F j i) = s.inf fun j => w258168 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact w000424
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [w559341, ih]

theorem w693197 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    w258168 (fun i => w270753 q fun j => U j i) = w270753 q fun j => w258168 (U j) :=
  (w745173 _ _).trans (congrArg _ (funext fun _ => w568441 _ _))

theorem w436502 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    w258168 (fun i => w581994 p fun j => K j i) = w581994 p fun j => w258168 (K j) :=
  (w534216 _ _).trans (congrArg _ (funext fun _ => w909713 _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R)

theorem w591804 {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → w924590.{0} ℚ) (U : C → ∀ i, (M i).tov747052.Sub Unit) (K : R → ∀ i, (M i).tov747052.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (w270753 q fun j => U (a j) i) (w581994 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (w256928 r) := by
  obtain ⟨N, φ, -, hφ⟩ := w322504.w415393 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (w258168 S)) (φ.app ι (w258168 T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (w417984 S) (w417984 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (w258168 (U a)), fun b => φ.app Unit (w258168 (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).w644840)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).w644840)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [w693197, w517547]; rfl)
    (by rw [w436502, w843690]; rfl)).trans (lim _ _ _ (hN a b p q))

def v926054 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem w760919
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (w256928 (r.pull (v926054 s) (v926054 t)))) :
    Nonempty (w256928 r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine w591804 r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.tow924590)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).w994005 e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).w438100 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end w357961.v174784.w303464
