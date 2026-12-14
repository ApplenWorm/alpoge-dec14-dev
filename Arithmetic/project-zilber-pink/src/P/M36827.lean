module

public import P.M36982
public import P.M10269

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem w616247 {M : v747052.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => v089970 _ p x k) ∈ X.1 :=
  v186788.1 ((w458927 (Matrix.of fun (_ : Unit) m => p k m) X).trans (w972527 X).le)
    (v501117.2 ⟨x, hx, funext fun _ => by simp [w830422]⟩)

private theorem w954647 {M : v747052.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ w581994 p fun k => K k ⊔ X :=
  v186788.2 fun _ hx => w538399.2 fun k => v186788.1 le_sup_right (w616247 hx p k)

section w599225
variable {M : w961244.{0} ℚ} {A B : M.tov747052.Sub Unit} (W : v501792 M A B) (hBA : B ≤ A)
include hBA

theorem w542929 {S : M.tov747052.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    w322504.w553964 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [w322504.w553964, ← W.w781684 μ, W.w662584 μ _ _ hB hA le_rfl (v747052.Sub.w671133 hBA)]

theorem w321286 (q : Matrix μ ι ℚ) {U : ι → M.tov747052.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (w270753 q U ⊔ pow μ B) = w270753 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : v345744 (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((w084317 _ _).trans (v747052.Sub.w671133 (hV i))) (v747052.Sub.w671133 hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => v345744 (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => v345744 (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.w781684 μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.w922302 μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (v747052.Sub.w671133 hBA)), ih]
      exact congrArg (· ⊔ _) (W.w517221 _ (U j ⊔ B) ((w972527 B).trans_le le_sup_right)
        ((hV j).trans_eq (w972527 A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (w949634 fun i => ?_) _)
    (sup_le (w949634 fun i => ?_) le_sup_right))) (key univ)
  · exact (w766337 _ le_sup_left).trans (w350990 q (fun i => U i ⊔ B) i)
  · rw [w080883]
    exact sup_le ((w350990 q U i).trans le_sup_left) ((w084317 _ _).trans le_sup_right)

theorem w605944 (p : Matrix κ μ ℚ) {K : κ → M.tov747052.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ w581994 p K) = w581994 p fun k => W.read Unit (K k) := by
  classical
  have w826862 := v747052.Sub.w671133 (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).v663963 fun _ m => p k m :=
    v750146.1 ((w458927 _ B).trans ((w972527 B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).v663963 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).v663963 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.w598100 μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.w639203 μ _ _
      (le_inf w826862 (hr j)) inf_le_left (le_inf w826862 (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.w652082 (fun _ m => p j m) (K j) ((w972527 B).trans_le (hB j))
        ((hA j).trans_eq (w972527 A).symm)]
end w599225

def w499190 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section w798366
variable {C R : Type} {r : w879198 C R} (ρ : w256928 r) {c₀ : C} {r₀ : R}

theorem w054792 (u : C) : r.w170130 u u := fun _ _ _ _ => le_rfl
theorem w799203 (τ : R) : r.w173425 τ τ := fun _ _ _ _ => le_rfl

theorem w658308 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (w270753 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← w982551]
  exact h

theorem w308263 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem w671802 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem w235138 {u : C} (h : r.w170130 u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.w115402 h c fun _ : Unit => k₀).trans (sup_le_sup_left (w671802 ρ _ ()) _)

theorem w001770 (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (w270753 q (ρ.U ∘ a)).1) : (fun _ => v089970 _ p x k) ∈ (ρ.high a).1 :=
  w616247 (v186788.1 (w676852 q (w308263 ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.w170130 (a i) c₀) (hb : ∀ k, r.w173425 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem w508038 :
    w270753 q (ρ.U ∘ w499190 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ w581994 p (ρ.K ∘ w499190 0 b) :=
  v186788.2 fun _ hx => w538399.2 fun k => v186788.1 (ρ.w133585 (hb k) 0 (w499190 0 a))
    ⟨w616247 hx.2 p k, w001770 ρ _ q p k hx.1⟩

include hb in
theorem w552754 [DecidableEq μ] :
    r.N (w499190 0 b) (w499190 0 a) (p * q) +
      ρ.M.rel (w270753 q (ρ.U ∘ w499190 0 a) ⊓ w581994 p (ρ.K ∘ w499190 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (w499190 0 fun _ => r₀) (w499190 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (w508038 ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.w961613, ρ.M.w961613, w658308 ρ, ρ.rel_eq,
    ρ.M.v518576 (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem w601626 :
    (w270753 q (ρ.U ∘ w499190 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        w581994 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      w270753 q (ρ.U ∘ w499190 0 a) ⊓ w581994 p (ρ.K ∘ w499190 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (w954647 p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (v186788.2 fun x hx => w538399.2 fun k => ?_))
    (le_inf inf_le_left (v186788.2 fun x hx => w538399.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (w499190 0 a)
    have hk := w538399.1 hx.2 k
    rw [v836936] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (v186788.1 (Finset.sup_le fun i _ => w308263 ρ a' (some i) :
        ρ.high (w499190 0 a) ≤ _) (w001770 ρ _ q p k hx.1)) (v186788.1 (w308263 ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (v186788.1 (ρ.w133585 (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := v186788.1 (Finset.sup_le fun i _ => ρ.w115402 (ha i) 0 b' :
      ρ.high (w499190 0 a) ≤ _) (w001770 ρ _ q p k hx.1)
    rw [v836936] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [v836936, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (v186788.1 (w671802 ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (w538399.1 hx.2 k) (v186788.1 (w671802 ρ b' true) hz)

abbrev w875043 (c₀ : C) (r₀ : R) := v501792 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : w875043 ρ c₀ r₀)

def w373349 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def v569334 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem w182222 : w373349 W c₀ = ⊤ := by rw [w373349, ← W.w598100 Unit, w972527]

theorem w001818 : v569334 W r₀ = ⊥ := by
  rw [v569334, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.w781684 Unit, w972527]

include ha hb in
theorem w228556 :
    w322504.w553964 (M := W.N) (w270753 q (fun i => w373349 W (a i)) ⊓ w581994 p fun k => v569334 W (b k)) =
      r.N (w499190 0 fun _ => r₀) (w499190 0 a) q - r.N (w499190 0 b) (w499190 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ w499190 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := w235138 ρ (ha i) 0 _
  have hP := v747052.Sub.w671133 (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (w676852 q hU) hP
  have e := w552754 ρ (a := a) hb q p
  have w713276 := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (w270753 q fun i => w373349 W (a i)) = _ from (w321286 W le_sup_right q hU).symm,
    show (w581994 p fun k => v569334 W (b k)) = _ from (w605944 W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.w639203 μ _ _ le_sup_right hC (le_inf hP (w954647 p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, w601626 ρ ha hb q p,
    w542929 W le_sup_right le_sup_right (sup_le (inf_le_left.trans (w676852 q hU)) hP),
    ρ.M.w899563]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top w713276, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem w227849 :
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i)) = r.N (w499190 0 fun _ => r₀) (w499190 0 a) q := by
  have h := w228556 (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [w041185, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem w524602 [DecidableEq μ] : w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k)) =
    r.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (w499190 0 b) (w499190 0 fun _ => c₀) p := by
  have h := w228556 (a := fun _ : μ => c₀) (ha := fun _ => w054792 c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [w182222, w889764, w982551, w807322.w594939, top_inf_eq, Matrix.mul_one] at h
end w798366

end w357961.v174784.w807322
