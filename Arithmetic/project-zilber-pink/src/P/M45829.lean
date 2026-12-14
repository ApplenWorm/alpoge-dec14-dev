import P.M34877
import P.M97296
import P.M29868

set_option autoImplicit false
noncomputable section
namespace w837530.w678882
open w581521 w175273 w175273.w892357 w175273.w323815 Matrix
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ}

theorem w419095 : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : w481439) (y : w037870) (t : w432984) (l1 : w436873) (h : w779333 B r M θ)
include a y t l1 h
theorem w311513 : w810138.F.w755641 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w930344 M ⊥) := by
  obtain ⟨𝒯, w097175⟩ := h.mod
  have w894543 := h.w499190.2.1
  have w743629 : ∀ S, w930344 M ⊥ S → w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨w743629, fun W w => ?_⟩
  have w355409 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, w785121⟩, m768693⟩ := (a.G.f.w602140 _ _ _ _ _ w097175).1.wf {S | w930344 M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (w355409 h₁).1).1.w831843 a.l, w175273.L.w105584 (w355409 h₁), fun _ _ _ _ => trivial, fun _ _ => w581521.L.w889875⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ w419095 x₁ (w355409 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => w884074 ⟨(p2 _ (w355409 h₁).1).2.1.ge (w355409 h).1, w175273.L.w105584 (w355409 h), w581521.L.w889875⟩⟩ fun S h => (w743629 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, w785121⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, w807182⟩
  have : Countable (w427199 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (w473129 B.D.n) := Units.val_injective.countable
  have : Countable (w810138.v460876 (g + r) ℤ) := inferInstanceAs (Countable (w810138.w613553 (g + r) → w810138.w613553 (g + r) → ℤ))
  have : Countable (w810138.w467740 (g + r)) := Subtype.countable
  have w778853 := (((l1 g r B).2 l x).2 n).2.1
  have w468464 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : w228282.w457624 g r M × B.D.w499190 M, (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z).Nonempty →
      w930344 M ⊥ (w892357.w059429 M (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, w916375⟩ := w436928 a y t w894543 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨w747348, w583709, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := w175273.L.w718281 a a1 w747348
    exact ⟨_, v, c1, le_inf u (w916375 _ u'), by rw [c2, a2, w583709, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := w581521.v286093.w660881 a.G.f.w508321 w097175 w ((Set.to_countable
    {p : w228282.w457624 g r M × B.D.w499190 M | (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z).Nonempty}).image
      fun p => w892357.w059429 M (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (w743629 _ (key p hp)).1) fun v w573381 => by
    obtain ⟨p, hp, o, o'⟩ := w568053 a w778853 (w785121 w573381)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := w573963 a w468464 (w253176 (Set.singleton_subset_iff.2 (w807182 w573381)) o)
    have m : p ∈ v460018 l x ∩ v481252 γ δ '' v460018 k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, w253176 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (m768693 ⟨key p hp, c⟩ (w253176 Set.inter_subset_left)) ((w253176 ?_).trans (w573963 a w468464))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.w556812 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.w079153 g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.w176739 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, w668408 (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, w175273.L.w105584 u, fun _ _ _ _ => trivial, w581521.L.w889875⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => w884074 (M := M) ((e p).2 (A p u))] at s
omit y in
theorem w118534 : w810138.F.w755641 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w060384 M ⊥) := by
  obtain ⟨𝒯, w097175⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have w743629 : ∀ S, w060384 M ⊥ S → w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨w743629, fun W w => ?_⟩
  have w355409 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have w609610 : ∀ p ∈ W, w060384 M ⊥ (v657442 M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ w419095 p (w355409 m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (w810138.w613553 (g + r) → w810138.w613553 (g + r) → ℚ))
  have := cs (w810138.v460876 (g + r) ℚ)
  have : Countable (w810138.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (w295602 B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (w810138.Lie (g + r) × Submodule ℚ (w295602 B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := w581521.v286093.w660881 a.G.f.w508321 w097175 w (𝒞 := v657442 M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => w892357.w059429 M {z | w668408 l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨w240665 ⊥ p, congrArg (w892357.w059429 M) (Set.ext ((L2 _ _).1 (L1 ⊥ w419095 p (w355409 m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (w743629 _ (w609610 p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, w884074 ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ w419095 p (w355409 m)).1).1).1⟩
  refine ⟨_, ⟨w609610 p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := w915989.w695619 a t l1 h.w499190.2.1 k (s m)
  exact w915989.w573963 a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((w915989.w208748 (w625678 a i.1 (j ⊥ u)) p).trans i.2)
end w837530.w678882
