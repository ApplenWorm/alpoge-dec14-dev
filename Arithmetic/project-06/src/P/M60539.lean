module

public import P.M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

open Classical in
def w051120 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem w008080 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (w051120 R f).map φ = w051120 S f := by
  ext k i; simp only [w051120, Matrix.map_apply]; split_ifs <;> simp
theorem w079189 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    w051120 R f * t = t.submatrix f id := by
  classical
  ext k m; simp [w051120, Matrix.mul_apply]
theorem w619555 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : w051120 R f * (w051120 R f).transpose = 1 := by
  ext k m; simp [w079189, w051120, Matrix.one_apply, hf.eq_iff]
theorem w220172 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (w051120 R fun i : ι => (i, j)).transpose * w051120 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, w051120, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem w020551 (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (w051120 R fun _ : Unit => j).transpose * w051120 R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, w051120, Matrix.one_apply, @eq_comm _ i']

section w696799
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem w120907 (f : κ → ι) (x : ι → W) : v089970 W (w051120 R f) x = fun k => x (f k) := by
  classical
  funext k; simp [w830422, w051120]
end w696799

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w942522 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, v695908, ih]

theorem v142627 (t : Matrix κ ι R) (B : M.Sub κ) : (B.v663963 t).map t ≤ B := v750146.2 le_rfl
theorem v870348 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).v663963 t := v750146.1 le_rfl
theorem v101918 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (v146988 t inf_le_left) (v146988 t inf_le_right)
theorem w605169 (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [w744018, map_smul]⟩
theorem v751309 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    v663963 t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => v860310.2 <| by
    rw [← v834731 (R := R) x, ← h, w963817, v860310.1 (v205885.1 hx), LinearMap.map_zero]
theorem v554012 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨v089970 M.W s y, v900321 _, by rw [← w963817, h, v834731]⟩
theorem w677185 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = v663963 (1 - t * s) ⊥ ⊓ A.v663963 s := by
  refine w998530 fun y => ?_
  simp only [v501117, v695908, v205885, v860310, w234840, v834731, w963817, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← w963817 s, h, v834731]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem w004256 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.v663963 (w051120 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [v205885, w120907]

theorem w458927 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine v998217.2 fun k => ?_
  have : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [w830422]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (v998217.1 hx i)
theorem v836588 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (w458927 t U) <| by
    rw [← v117787 (pow κ U), ← h, ← v708928]
    exact v146988 t (w458927 s U)
theorem w972527 (U : M.Sub Unit) : pow Unit U = U :=
  w998530 fun x => by rw [v998217]; exact ⟨fun h => h (), fun h _ => h⟩
theorem w264154 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.w530411 A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).w530411 (A'.map t') := by
  refine w998530 fun y => ?_
  simp only [v501117, w509559, w458368, w237600, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem w182493 {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.w530411 A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine w998530 fun y => ?_
  simp only [v501117, w509559, v041526, w015096]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem w198665 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    v361912 A = Finset.univ.inf fun j => (A j).v663963 (w051120 R fun i => (i, j)) :=
  w998530 fun x => by simp only [v089462, w942522, v205885, Finset.mem_univ, forall_true_left, w120907]
theorem w730841 [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).v663963 (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, v089970 M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, v089970 M.W (I j) (v089970 M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w237600]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, w228837, w963817, ih]
  rw [← v834731 (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, w942522.1 hx j hj, rfl⟩
theorem w911958 {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (w051120 R fun i => (i, j)).transpose ≤ v361912 A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine v089462.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [w830422, w051120, h] using hx
  · simp only [w830422, w051120, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem w037005 (U : ι → M.Sub Unit) (j : ι) : (U j).map (w051120 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').v663963 (w051120 R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine w942522.2 fun j' _ => w004256.2 ?_
  by_cases h : j' = j
  · simpa [w830422, w051120, h] using hx
  · simp only [w830422, w051120, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end v747052.Sub

end w357961
