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
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.v117787, Sub.w814341] at h

theorem v518576 {A B B' : M.tov747052.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.w961613 A B, h, M.w961613]

theorem w473026 {A A' : M.tov747052.Sub ι} (h : A ≤ A') (B : M.tov747052.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← w899563 M A B, ← w899563 M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem w895721 (A : M.tov747052.Sub ι) {B B' : M.tov747052.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.w961613 A B, ← M.w961613 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem v287395 {A A' B B' : M.tov747052.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (w473026 M hA B).trans (w895721 M A' hB)

theorem w668624 (A B C : M.tov747052.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := w895721 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.w961613, M.w961613]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (w473026 M inf_le_right C)

theorem w800780 (A B C : M.tov747052.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [v518576 M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact w473026 M inf_le_left B

theorem w650781 (A B C : M.tov747052.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := w473026 M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := w899563 M _ _
    _ ≤ M.rel A B := w895721 M A le_sup_left

theorem w168318 (A A' B B' : M.tov747052.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (w668624 M _ (A' ⊔ B) _).trans (add_le_add (w650781 M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact w650781 M B B' A'

theorem w989939 (A A' B B' : M.tov747052.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (w668624 M _ (A' ⊓ B) _).trans (add_le_add (w800780 M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact w800780 M B B' A'

theorem v817723 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.v663963 t) :=
  (w899563 M _ _).symm.trans (M.rel_map t A B)

theorem w112482 (t : Matrix κ ι R) (A B : M.tov747052.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [v817723]
  exact w895721 M A (Sub.v870348 t B)

theorem w623030 (t : Matrix κ ι R) (A B : M.tov747052.Sub κ) :
    M.rel (A.v663963 t) (B.v663963 t) ≤ M.rel A B := by
  rw [← v817723]
  exact w473026 M (Sub.v142627 t A) B

theorem w545769 (e : κ ≃ ι) (A B : M.tov747052.Sub κ) :
    M.rel (A.v663963 (w996693 R e)) (B.v663963 (w996693 R e)) = M.rel A B := by
  have key : ∀ C : M.tov747052.Sub κ, (C.v663963 (w996693 R e)).v663963 (w996693 R e.symm) = C := fun C => by
    ext x
    rw [Sub.w336600, Sub.w336600, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (w623030 M _ A B) ?_
  have h := w623030 M (w996693 R e.symm) (A.v663963 (w996693 R e)) (B.v663963 (w996693 R e))
  rwa [key, key] at h

theorem w510541 {J : Type} [Fintype J] {N : v747052.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.v361912 C).map (w996693 R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.w708436]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.v089462.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.v089462.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem w598377 {J : Type} [Fintype J] [DecidableEq J] {N : v747052.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.v361912 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.v361912 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.v089462, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem w304007 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.tov747052.Sub ι)
    (s : Finset J) :
    M.rel (Sub.v361912 A) (Sub.v361912 fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [w616425]
  | @insert a s ha ih =>
    set P : M.tov747052.Sub (ι × J) := Sub.v361912 fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have w469651 : (Sub.v361912 fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).v663963 (w996693 R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.v695908, w598377, Sub.w336600, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have w239323 : P ≤ Sub.v361912 A := Sub.v571246 fun j => by split_ifs <;> simp
    have w428092 : P.map (w996693 R fun i => (i, a)) = A a := by
      rw [hP, w510541]
      simp [ha]
    rw [Finset.sum_insert ha, w469651, M.rel_add inf_le_left w239323, ih, M.w961613, ← v817723, w428092,
      add_comm]

theorem w867298 {J : Type} [Fintype J] (A B : J → M.tov747052.Sub ι) :
    M.rel (Sub.v361912 A) (Sub.v361912 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.w110780, M.w961613] using w304007 M A B Finset.univ

theorem w372884 (A B : M.tov747052.Sub κ) :
    M.rel (A.w581994 ι) (B.w581994 ι) = Fintype.card ι * M.rel A B := by
  refine (w545769 M (Equiv.prodComm κ ι) _ _).trans ((w867298 M _ _).trans ?_)
  simp

theorem w524404 (ι : Type) [Fintype ι] (U V : M.tov747052.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.tov747052.Sub Unit,
      X.pow ι = (Sub.v361912 fun _ : ι => X).v663963 (w996693 R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.v089462, Sub.v998217]
  rw [hp, hp, w545769, w867298]
  simp

private theorem w279749 {N : v747052.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.w530411 B).map (w996693 R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.w708436]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.w509559.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.w509559.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem w021367 {N : v747052.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.w530411 B).map (w996693 R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.w708436]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.w509559.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.w509559.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem w211885 {N : v747052.{u} R} :
    (⊥ : N.Sub ι).v663963 (w996693 R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).w530411 (⊤ : N.Sub κ) := by
  rw [Sub.w747032, Sub.v726718, inf_top_eq]

private theorem w682352 {N : v747052.{u} R} :
    (⊥ : N.Sub κ).v663963 (w996693 R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).w530411 (⊥ : N.Sub κ) := by
  rw [Sub.w747032, Sub.v726718, top_inf_eq]

theorem w619094 (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.w530411 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.w530411 B) ((⊥ : M.tov747052.Sub ι).w530411 B) = M.rel A ⊥ := by
    rw [v518576 M (B' := (⊥ : M.tov747052.Sub ι).v663963 (w996693 R Sum.inl))
      (by rw [w211885, Sub.w353628, Sub.w353628]; simp), ← v817723, w279749]
  have h2 : M.rel ((⊥ : M.tov747052.Sub ι).w530411 B) ⊥ = M.rel B ⊥ := by
    rw [v518576 M (B' := (⊥ : M.tov747052.Sub κ).v663963 (w996693 R Sum.inr))
      (by rw [w682352, Sub.w353628]; simp), ← v817723, w021367]
  rw [M.rel_add bot_le (Sub.w175913 bot_le le_rfl), h1, h2]

theorem w310734 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.tov747052.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.tov747052.Sub ι} {A' B : M.tov747052.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.tov747052.Sub (ι ⊕ κ),
      G = Γ ⊓ A.v663963 (w996693 R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (w996693 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.w708436, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.v695908.2 ⟨(hΓ _).2 rfl, Sub.w336600.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.w336600.1 (Sub.v695908.1 hz).2,
        ((hΓ z).1 (Sub.v695908.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (w996693 R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.w708436, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.v695908.2 ⟨(hΓ _).2 rfl, Sub.w336600.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.w336600.1 (Sub.v695908.1 hz).2⟩
  have h3 : G ⊓ B'.v663963 (w996693 R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.v663963 (w996693 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.v695908, Sub.w336600, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (w996693 R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.v663963 (w996693 R (Sum.inr : κ → ι ⊕ κ))) := v817723 M   _ _ _
    _ = M.rel G (B'.v663963 (w996693 R (Sum.inl : ι → ι ⊕ κ))) := v518576 M h3.symm
    _ = M.rel (G.map (w996693 R (Sum.inl : ι → ι ⊕ κ))) B' := (v817723 M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem w879838 (t : Matrix κ ι M.tov747052.w775052) (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) :
    M.rel (A.w499642 t) B = M.rel A (B.w747238 t) := by
  obtain ⟨Γ, w755903, hΓ⟩ := w285119 (M := M.tov747052) t
  exact w310734 M (Γ := ⟨Γ, w755903⟩) hΓ rfl rfl

private theorem w360585 [DecidableEq ι] (f : M.tov747052.w775052) :
    w965147 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [w442151, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem w556302 (f : M.tov747052.w775052) (A B : M.tov747052.Sub ι) :
    M.rel (A.v945542 f) B = M.rel A (B.w884235 f) := by
  classical
  obtain ⟨Γ, w755903, hΓ⟩ := w285119 (M := M.tov747052) (Matrix.diagonal fun _ : ι => f)
  refine w310734 M (Γ := ⟨Γ, w755903⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← w360585 M f]
  exact hΓ x

end w357961.w289466
