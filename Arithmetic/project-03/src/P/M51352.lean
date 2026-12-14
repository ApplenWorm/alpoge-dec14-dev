module

public import P.M03434
public import P.M84607
public import P.M60539

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w289466
universe u
open v747052 v747052.Sub

variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w616425 (A : M.tov747052.Sub ι) : M.rel A A = 0 := M.w644840 le_rfl

theorem w899563 (A B : M.tov747052.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.v117787, w814341] using M.rel_map 1 A B

theorem v518576 {A B B' : M.tov747052.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.w961613, h, M.w961613]

theorem w473026 {A A' : M.tov747052.Sub ι} (h : A ≤ A') (B : M.tov747052.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := v518576 M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (w899563 M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.w961613 _ _

theorem w895721 (A : M.tov747052.Sub ι) {B B' : M.tov747052.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.w961613 A B, ← M.w961613 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem v287395 {A A' B B' : M.tov747052.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (w473026 M hA B).trans (w895721 M A' hB)

theorem w668624 (A B C : M.tov747052.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := w895721 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.w961613, M.w961613]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (w473026 M inf_le_right C)

theorem w800780 (A B C : M.tov747052.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (v518576 M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (w473026 M inf_le_left B)

theorem w650781 (A B C : M.tov747052.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (w473026 M (sup_le_sup_left le_sup_right A) _).trans
    ((w899563 M A (B ⊔ C)).trans_le (w895721 M A le_sup_left))

theorem w168318 (A A' B B' : M.tov747052.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (w668624 M _ (A' ⊔ B) _).trans (add_le_add (w650781 M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact w650781 M _ _ _

theorem w989939 (A A' B B' : M.tov747052.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (w668624 M _ (A' ⊓ B) _).trans (add_le_add (w800780 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact w800780 M _ _ _

theorem v817723 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.v663963 t) := by rw [← M.rel_map, w899563]

theorem w112482 (t : Matrix κ ι R) (A B : M.tov747052.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (v817723 M t A _).trans_le (w895721 M A (v870348 t B))

theorem w623030 (t : Matrix κ ι R) (A B : M.tov747052.Sub κ) : M.rel (A.v663963 t) (B.v663963 t) ≤ M.rel A B :=
  (v817723 M t _ B).ge.trans (w473026 M (v142627 t A) B)

theorem w545769 (e : κ ≃ ι) (A B : M.tov747052.Sub κ) :
    M.rel (A.v663963 (w996693 R e)) (B.v663963 (w996693 R e)) = M.rel A B := by
  have top : (⊤ : M.tov747052.Sub ι).map (w996693 R e) = ⊤ :=
    top_unique fun y _ => w708436.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← v817723, v116500, top, top_inf_eq]

theorem w510541 {J : Type} [Fintype J] {N : v747052.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.v361912 C).map (w996693 R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => w708436.trans ⟨fun ⟨x, hx, e⟩ => e ▸ v089462.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, v089462.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem w598377 {J : Type} [Fintype J] [DecidableEq J] {N : v747052.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.v361912 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.v361912 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [v089462, v089462, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem w304007 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.tov747052.Sub ι) (s : Finset J) :
    M.rel (Sub.v361912 A) (Sub.v361912 fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using w616425 M _
  | insert j s hj ih =>
    have cut : (Sub.v361912 fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.v361912 fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).v663963 (w996693 R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [v695908, w598377, w598377, Finset.forall_mem_insert, w336600]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.v361912 fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.v361912 A :=
      fun x hx => (w598377.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.w961613, ← v817723, w510541, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem w867298 {J : Type} [Fintype J] (A B : J → M.tov747052.Sub ι) :
    M.rel (Sub.v361912 A) (Sub.v361912 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← w304007, ← M.w961613, ← w110780]
  simp

theorem w372884 (A B : M.tov747052.Sub κ) : M.rel (A.w581994 ι) (B.w581994 ι) = Fintype.card ι * M.rel A B := by
  refine (w545769 M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [w867298, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w524404 (ι : Type) [Fintype ι] (U V : M.tov747052.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.tov747052.Sub Unit, X.pow ι = (Sub.v361912 fun _ : ι => X).v663963 (w996693 R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [v998217, w336600, v089462]; rfl
  rw [pow, pow, w545769, w867298, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w619094 (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) : M.rel (A.w530411 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.w530411 B).map (w996693 R Sum.inl) = A := Sub.ext fun y => w708436.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.tov747052.Sub ι).w530411 B).map (w996693 R Sum.inr) = B := Sub.ext fun y => w708436.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.tov747052.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.w530411 B) ((⊥ : M.tov747052.Sub ι).w530411 B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, v817723]
    refine v518576 M ?_
    simp only [w747032]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.tov747052.Sub ι).w530411 B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, v817723]
    refine v518576 M ?_
    rw [← w115546, w353628]
    simp only [w747032, inf_idem, v584414, inf_assoc]
  rw [M.rel_add bot_le (w175913 bot_le le_rfl), h₁, h₂]

theorem w310734 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.tov747052.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.tov747052.Sub ι}
    {A' B : M.tov747052.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.v663963 (w996693 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) w336600
  have left : G.map (w996693 R Sum.inl) = A := Sub.ext fun y => w708436.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (w996693 R Sum.inr) = A' := Sub.ext fun y => by
    rw [w708436, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, v817723, v817723]
  refine v518576 M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine w336600.trans (Iff.trans ?_ w336600.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem w879838 (t : Matrix κ ι M.tov747052.w775052) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.w499642 t) B = M.rel A (B.w747238 t) := by
  obtain ⟨Γ, hΓ, mem⟩ := w285119 t
  exact w310734 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem w556302 (f : M.tov747052.w775052) (A B : M.tov747052.Sub ι) :
    M.rel (A.v945542 f) B = M.rel A (B.w884235 f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := w285119 (Matrix.diagonal fun _ : ι => f)
  have diag : w965147 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [w442151, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact w310734 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end w357961.w289466
