module

public import P.M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

open Classical in
def w051120 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem w008080 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (w051120 R f).map φ = w051120 S f := w973575 φ f
theorem w079189 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    w051120 R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [w051120, Matrix.mul_apply]
theorem w619555 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : w051120 R f * (w051120 R f).transpose = 1 := by
  ext k k'
  simp [w079189, w051120, Matrix.one_apply, hf.eq_iff]
theorem w220172 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (w051120 R fun i : ι => (i, j)).transpose * w051120 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, w051120, Matrix.one_apply, ite_and]
theorem w020551 (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (w051120 R fun _ : Unit => j).transpose * w051120 R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, w051120, Matrix.one_apply]

section w696799
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem w120907 (f : κ → ι) (x : ι → W) : v089970 W (w051120 R f) x = fun k => x (f k) :=
  w491894 f x
end w696799

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w942522 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (v900321 _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, v695908, ih]; simp

theorem v142627 (t : Matrix κ ι R) (B : M.Sub κ) : (B.v663963 t).map t ≤ B :=
  (v144200 t).l_u_le B
theorem v870348 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).v663963 t :=
  (v144200 t).le_u_l A
theorem v101918 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (v146988 t inf_le_left) (v146988 t inf_le_right)
theorem w605169 (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [w432579]; rintro _ ⟨x, hx, rfl⟩
  exact v501117.2 ⟨c • x, A.1.smul_mem c hx, by rw [w744018, map_smul]⟩
theorem v751309 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    v663963 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (w432579.2 fun x hx => ?_) bot_le
  rw [v205885, v860310] at hx
  rw [v860310, ← v834731 (R := R) (W := M.W) x, ← h, w963817, hx, map_zero]
theorem v554012 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (w432579.2 fun y _ => ?_)
  exact v501117.2 ⟨v089970 M.W s y, v900321 _, by rw [w240270, h, v834731]⟩
theorem w677185 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = v663963 (1 - t * s) ⊥ ⊓ A.v663963 s := by
  apply w998530; intro y
  rw [v695908, v205885, v205885, v860310, v501117, w234840, v834731, w963817, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : v089970 M.W s (v089970 M.W t x) = x := by rw [w240270, h, v834731]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem w004256 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.v663963 (w051120 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  w336600

theorem w458927 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [w432579]; intro y hy
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  rw [v998217] at hx ⊢; intro k
  have e : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [w830422, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem v836588 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (w458927 t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [v708928, h, v117787]
    _ ≤ (pow ι U).map t := v146988 t (w458927   s U)
theorem w972527 (U : M.Sub Unit) : pow Unit U = U :=
  w998530 fun x => by rw [v998217]; exact ⟨fun h => h (), fun h _ => h⟩
theorem w264154 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.w530411 A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).w530411 (A'.map t') := by
  apply w998530; intro y
  simp only [v501117, w509559, w458368, w237600, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, w986238⟩, ⟨b, hb, w779527⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun w986238 i, congrFun w779527 i]⟩
theorem w182493 {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.w530411 A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply w998530; intro w
  simp only [v501117, w509559, v041526, w015096]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem w198665 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    v361912 A = Finset.univ.inf fun j => (A j).v663963 (w051120 R fun i => (i, j)) :=
  v288430 A
theorem w730841 [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).v663963 (P j)) ≤ B := by
  rw [w432579]; intro x hx
  rw [w942522] at hx
  have key : v089970 M.W (∑ j, I j * P j) x = ∑ j, v089970 M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => v089970 M.W t x) (w228837 · · x)) _ _
  rw [← v834731 (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => w432579.1 (hA j) _
    (v501117.2 ⟨_, v205885.1 (hx j (Finset.mem_univ j)), (w963817 _ _ _).symm⟩)
theorem w911958 {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (w051120 R fun i => (i, j)).transpose ≤ v361912 A := by
  rw [w432579]; intro y hy
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  rw [v089462]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [w830422, w051120]
  · convert (A j').1.zero_mem using 1; funext i; simp [w830422, w051120, hj]
theorem w037005 (U : ι → M.Sub Unit) (j : ι) : (U j).map (w051120 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').v663963 (w051120 R fun _ => j') := by
  rw [w432579]; intro y hy
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  rw [w942522]; intro j' _
  rw [w004256]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [w830422, w051120]
  · convert (U j').1.zero_mem using 1; funext u; simp [w830422, w051120, hj]
end v747052.Sub

end w357961
