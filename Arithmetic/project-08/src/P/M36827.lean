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

section w599225
variable {M : w961244.{0} ℚ} {A B : M.tov747052.Sub Unit} (W : v501792 M A B) (hBA : B ≤ A)
include hBA

theorem w542929 {S : M.tov747052.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    w322504.w553964 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [w322504.w553964, ← W.w781684, W.w662584 μ S _ hB hA le_rfl (w671133 hBA)]

theorem w905562 (v : μ → ℚ) {U : M.tov747052.Sub Unit} (hU : U ≤ A) :
    W.read μ (v345744 v U ⊔ pow μ B) = v345744 v (W.read Unit (U ⊔ B)) := by
  have h := W.w517221 (fun i (_ : Unit) => v i) (U ⊔ B) ((w972527 B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (w972527 A).ge)
  have e : v345744 v (U ⊔ B) ⊔ pow μ B = v345744 v U ⊔ pow μ B := by
    rw [w080883, sup_assoc, sup_eq_right.2 (w084317 v B)]
  exact (congrArg _ e.symm).trans h

theorem w321286 (q : Matrix μ ι ℚ) {U : ι → M.tov747052.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (w270753 q U ⊔ pow μ B) = w270753 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, v345744 (fun m => q m i) (U i) ≤ pow μ A := fun i => (w084317 _ _).trans (w671133 (hU i))
  unfold w270753
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.w781684 μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.w922302 μ _ _ le_sup_right
      (sup_le (hle i) (w671133 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (w671133 hBA)), ih,
      w905562 W hBA _ (hU i)]

theorem w605944 (p : Matrix κ μ ℚ) {K : κ → M.tov747052.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ w581994 p K) = w581994 p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).v663963 fun _ m => p k m := fun k =>
    v750146.1 ((w458927 _ B).trans ((w972527 B).le.trans (hB k)))
  unfold w581994
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.w598100 μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.w639203 μ _ _
      (le_inf (w671133 hBA) (hle k)) inf_le_left (le_inf (w671133 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.w652082 _ _ ((w972527 B).le.trans (hB k)) ((hA k).trans (w972527 A).ge))
end w599225

def w499190 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section w798366
variable {C R : Type} {r : w879198 C R} (ρ : w256928 r) {c₀ : C} {r₀ : R}

theorem w054792 (u : C) : r.w170130 u u := fun _ _ _ _ => le_rfl
theorem w799203 (τ : R) : r.w173425 τ τ := fun _ _ _ _ => le_rfl

theorem w658308 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (w270753 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, w982551] at h

theorem w308263 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem w671802 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem w235138 {u : C} (h : r.w170130 u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.w115402 h c fun _ : Unit => k₀).trans (sup_le_sup_left (w671802 ρ (fun _ : Unit => k₀) ()) _)

theorem w001770 (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (w270753 q (ρ.U ∘ a)).1) : (fun _ => v089970 _ p x k) ∈ (ρ.high a).1 :=
  v998217.1 (w458927 p _ ⟨x, w676852 q (w308263 ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.w170130 (a i) c₀) (hb : ∀ k, r.w173425 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem w508038 :
    w270753 q (ρ.U ∘ w499190 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ w581994 p (ρ.K ∘ w499190 0 b) := fun x hx =>
  w538399.2 fun k => ρ.w133585 (hb k) 0 (w499190 0 a)
    ⟨v998217.1 (w458927 p _ ⟨x, hx.2, rfl⟩) k, w001770 ρ _ q p k hx.1⟩

include hb in
theorem w552754 [DecidableEq μ] :
    r.N (w499190 0 b) (w499190 0 a) (p * q) +
      ρ.M.rel (w270753 q (ρ.U ∘ w499190 0 a) ⊓ w581994 p (ρ.K ∘ w499190 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (w499190 0 fun _ => r₀) (w499190 0 a) q := by
  have h₀ := w508038 ρ (a := a) hb q p
  rw [← ρ.rel_eq, show w499190 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← w658308 ρ,
    ← ρ.M.w961613 (w270753 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.w961613]
  congr 1
  refine ρ.M.v518576 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem w601626 :
    (w270753 q (ρ.U ∘ w499190 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ w581994 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      w270753 q (ρ.U ∘ w499190 0 a) ⊓ w581994 p (ρ.K ∘ w499190 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ w581994 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    w538399.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (v998217.1 (w458927 p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine w998530 fun x => and_congr_right fun hx => w538399.trans (Iff.trans (forall_congr' fun k => ?_) w538399.symm)
  have hy := w001770 ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => v089970 _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := v041526.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.w133585 (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (w499190 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (w499190 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (w499190 0 a) :=
      Finset.sup_le fun i _ => w308263 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (w499190 0 a)) (some i)
    have h₂ := w308263 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (w499190 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (w499190 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.w115402 (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := v041526.1 (h₁ hy)
    refine v041526.2 ⟨u, ⟨hu, ?_⟩, z, w671802 ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (w671802 ρ β false hz)

abbrev w875043 (c₀ : C) (r₀ : R) := v501792 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : w875043 ρ c₀ r₀)

def w373349 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def v569334 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem w182222 : w373349 W c₀ = ⊤ := by rw [w373349, ← W.w598100 Unit, w972527]

theorem w001818 : v569334 W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (w972527 _).symm)).trans (W.w781684 Unit)

include ha hb in
theorem w228556 :
    w322504.w553964 (M := W.N) (w270753 q (fun i => w373349 W (a i)) ⊓ w581994 p fun k => v569334 W (b k)) =
      r.N (w499190 0 fun _ => r₀) (w499190 0 a) q - r.N (w499190 0 b) (w499190 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ w499190 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => w235138 ρ (ha i) 0 _
  have hX := sup_le (w676852 q hU) (w671133 le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ w581994 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    w538399.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (v998217.1 (w458927 p _ ⟨x, hx, rfl⟩) k)
  have h₁ := w321286 W le_sup_right q hU
  have h₂ := w605944 W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := w552754 ρ (a := a) hb q p
  unfold w373349 v569334
  erw [← h₁]
  rw [← h₂, ← W.w639203 μ _ _ le_sup_right hX (le_inf (w671133 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, w601626 ρ ha hb, w542929 W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.w899563, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem w227849 : w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i)) = r.N (w499190 0 fun _ => r₀) (w499190 0 a) q := by
  have h := w228556 (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [w041185, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem w524602 [DecidableEq μ] : w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k)) =
    r.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (w499190 0 b) (w499190 0 fun _ => c₀) p := by
  have h := w228556 (a := fun _ : μ => c₀) (fun _ => w054792 c₀) hb 1 p W
  rwa [w182222, w889764, w982551, w594939, top_inf_eq, Matrix.mul_one] at h
end w798366

end w357961.v174784.w807322
