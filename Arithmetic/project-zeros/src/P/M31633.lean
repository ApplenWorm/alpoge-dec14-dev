module

public import P.M75375
public import P.M87874

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w179441
universe u
open v747052 v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev w190780 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem w525049 (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    v089970 M.W (w190780 κ t) x = fun p => v089970 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [w830422, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem w313411 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.v361912 Y).map (w190780 J t) = Sub.v361912 fun j => (Y j).map t := by
  ext x
  simp only [v501117, v089462, w525049]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem w068097 (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.v361912 Y).v663963 (w190780 J t) = Sub.v361912 fun j => (Y j).v663963 t := by
  ext x
  simp only [v205885, v089462, w525049]

theorem w900477 {A B : M.Sub κ} (h : B ≤ A) : B.w581994 ι ≤ A.w581994 ι :=
  Sub.v698166 _ (Sub.v571246 fun _ => h)

theorem w016701 (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).w530411 (U.pow κ) := by
  ext x
  simp only [v998217, w509559, Sum.forall]

omit [Fintype ι] in
theorem w219884 [DecidableEq ι] (e : ι ≃ κ) : w996693 R e * w996693 R e.symm = 1 := by
  rw [w970506, Equiv.symm_comp_self, w382120]

theorem w569755 (e : ι ≃ κ) (A : M.Sub ι) : A.v663963 (w996693 R e) = A.map (w996693 R e.symm) := by
  classical
  exact (Sub.w922803 (by simpa using w219884 (R := R) e.symm) (w219884 e) A).symm

theorem w174755 (e : ι ≃ κ) (A : M.Sub ι) :
    (A.v663963 (w996693 R e)).v663963 (w996693 R e.symm) = A := by
  classical
  simp [Sub.v915491, w219884]

theorem w198527 (e : ι ≃ κ) {A B : M.Sub ι} : A.v663963 (w996693 R e) ≤ B.v663963 (w996693 R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [w174755] using Sub.v698166 (w996693 R e.symm) h, Sub.v698166 _⟩

def w876644 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.v663963 (w996693 R e)
  invFun B := B.v663963 (w996693 R e.symm)
  left_inv := fun A => w174755 e A
  right_inv := fun B => by simpa using w174755 e.symm B
  map_rel_iff' := w198527 e

theorem w484325 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (w876644 e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.w336600
theorem w618945 {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((w876644 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.w336600

theorem w196535 (N : w924590.{u} R) (e : ι ≃ κ) (A B : N.tov747052.Sub ι) :
    N.rel (w876644 e A) (w876644 e B) = N.rel A B := by
  classical
  simpa [w876644, w569755] using N.w101176 (w219884 e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := w876644 (Equiv.prodPUnit ι).symm
theorem w744000 {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := w484325
theorem w580741 (A : M.Sub ι) : up ι A = Sub.v361912 fun _ : Unit => A := by
  ext x
  rw [w744000, v089462]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem w699019 (U : M.Sub Unit) : up ι (U.pow ι) = U.w581994 ι := by
  ext x
  rw [w744000, v998217, Sub.w538399]
theorem w383175 (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (w190780 Unit t) := by
  rw [w580741, w580741, w313411]
theorem w642228 (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.v663963 t) = (up ι' A).v663963 (w190780 Unit t) := by
  rw [w580741, w580741, w068097]
theorem w222933 (N : w924590.{u} R) (A B : N.tov747052.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  w196535 N _ A B

def w683382 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  w876644 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.v361912 Y)
theorem w552810 {Y : J → M.Sub ι} {x} : x ∈ (w683382 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  w484325.trans v089462
theorem w915278 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : w683382 Y ≤ w683382 Z :=
  (w876644 _).monotone (Sub.v571246 h)
theorem w511191 (U : J → M.Sub Unit) : (w683382 fun j => (U j).pow ι) = (Sub.v361912 U).w581994 ι := by
  ext x
  simp only [w552810, Sub.w538399, v998217, v089462]
  exact forall_comm
theorem w649632 (N : w924590.{u} R) (Y Z : J → N.tov747052.Sub ι) :
    N.rel (w683382 Y) (w683382 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [w683382, w683382, w196535, w924590.w867298]
theorem w689129 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (w683382 Y).map (w190780 (Unit × J) t) ≤ w683382 fun j => (Y j).map t := by
  refine Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  exact w552810.2 fun j => v501117.2 ⟨_, w552810.1 hx j, by rw [w525049]⟩

private theorem w458927 (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  refine v998217.2 fun k => ?_
  have e : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [w830422, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (v998217.1 hx i)

theorem w887983 (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.v732127]
  exact sup_le_sup
    (le_inf (v146988 _ inf_le_left) ((v146988 _ inf_le_right).trans (w458927 t a)))
    (w458927 t b)

theorem w279828 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.w530411 T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).w530411 (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [w016701, w016701, w353628, ← w264073]

theorem w118719 {N : w322504.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = w322504.w553964 (S ⊓ a) - w322504.w553964 (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [w924590.w899563, w924590.v518576 _ e, w322504.w462199 (inf_le_inf_left _ h)]

section w599178
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem w146506 (S : (v747052.v728589 A B hBA).Sub ι) : w062822 S ≤ A.w581994 ι :=
  (w025580.2 le_top).trans_eq w388016
theorem w011427 (S : (v747052.v728589 A B hBA).Sub ι) : B.w581994 ι ≤ w062822 S :=
  w643156.symm.trans_le (w025580.2 bot_le)
theorem w384060 {X : M.Sub (ι × κ)} (h₁ : B.w581994 ι ≤ X) (h₂ : X ≤ A.w581994 ι) :
    w062822 (w629082 hBA X) = X := by
  rw [w799046, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem w008685 {S : (v747052.v728589 A B hBA).Sub ι} {T : (v747052.v728589 A B hBA).Sub ι'} {x} :
    x ∈ (w062822 (S.w530411 T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (w062822 S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (w062822 T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.w509559.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.w509559.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end w599178

theorem w139986 {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    w062822 (w629082 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [w799046, OrderIso.map_sup, OrderIso.map_inf, w699019, w699019]

end w357961.w179441
