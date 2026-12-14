import P.M11038
import P.M83302
import P.M87142

set_option autoImplicit false
noncomputable section
namespace w399838.G
open w581521 w581521.v568754 w581521.w854751 Set
open v805736.w446365 (w253824)

theorem w527623 (v : w579524) {D : w063846} {Γ} (ar : v724242 D.L D.y₀ Γ) {C : ℕ → ℕ} (h : w931419 D.L D.y₀ Γ C) : w931638 D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := w441847 v ar
  obtain ⟨c1, c2, w915672⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | w061664 D.L D.y₀ Γ V W}, w069454 D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => w915672 W (l w)⟩
  unfold w061664 w316019 at k
  unfold dim v043199 w989219 at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : w810138.F.w989219 D.X (w296653 D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := w199134 (X := D.X) (𝓕 := w296653 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨w265577 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [w873941 v.n1 a.n t]
    omega
  have f := k {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, w733592 D.L D.y₀ Γ T → w810138.F.dim D.X (w296653 D Γ) V + w810138.F.dim D.X (w296653 D Γ) T < w810138.F.dim D.X (w296653 D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, w838305, w862646⟩ := U.w532059.w920557 v.n1 a.n (w733592 D.L D.y₀ Γ) (a.v749107 (w253824 w.1 j.1)).1
      (a.w604837 w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨w838305, w838305.2.1, fun z => ?_⟩, x1 (w828154 _ _ rfl)⟩
    have := w199134 (X := D.X) (𝓕 := w296653 D Γ) t (a.w604837 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [w838305.2.1.antisymm z, w873941 v.n1 a.n s] at w862646
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : w810138.F.dim D.X (w296653 D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : w810138.F.dim D.X (w296653 D Γ) T + 2 ≤ w810138.F.dim D.X (w296653 D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (w265577 v.n1 a.n (a.v749107 (w253824 w.1 j.1)).1 y.1.1
    (a.w604837 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem w852761 (v : w579524) (h : w237394) : w624524 := fun n L J Γ s m a i =>
  w527623 (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end w399838.G
