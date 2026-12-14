import P.M00159
import P.M81612
import P.M75138
import P.M58304
set_option autoImplicit false
noncomputable section
namespace w399838.B.w529675
open w581521 Set w299695

@[reducible] def w845128 (n : ℕ) : MulAction (w473129 n) (w295602 n ℝ) where
  smul := v089970
  one_smul := v568754.v834731
  mul_smul := v568754.w963817
attribute [local instance] w845128
variable {D : w063846} {Γ N : Subgroup (w473129 D.n)} {i R : ℕ}
theorem w365333 (h : v185394 D.L D.y₀ Γ i) : v724242 D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.w249175) (w357546 : v568754.w846000) (w131407 : w645653)
include lv w357546
theorem v510590 (h : v185394 D.L D.y₀ Γ i) : v556251 D.L D.y₀ Γ = w810138.F.v556251 D.X (v568754.w296653 D Γ) :=
  funext fun W => propext (w357546 D Γ (fun γ g => v568754.w648609 lv (h.1 γ g)) W)
theorem v308409 (h : v185394 D.L D.y₀ Γ i) {V} (c : v556251 D.L D.y₀ Γ V) : w059429 Γ V ⊆ V := by
  rw [v510590 lv w357546 h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include w131407
theorem w130284 (h : v185394 D.L D.y₀ Γ i) : w873598 (v556251 D.L D.y₀ Γ) (v468098 D.L D.y₀ Γ) := by
  have w484959 : ∀ {δ V}, v468098 D.L D.y₀ Γ δ V → v556251 D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨w484959, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (w131407 D Γ (w365333 h)).1.wf (range fun δ : ℕ => {J ∈ v202846 D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, w232148 D.L D.y₀ Γ k f},
    ∀ B, w012146 D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← v510590 lv w357546 h]
      exact w484959 (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem w020806 (w962180 : w564513) (h : v185394 D.L D.y₀ N i) (h' : v185394 D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.w499190 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (w473129 D.n), T.card ≤ i ∧ w297251 Γ T (i ^ 2) (v556251 D.L D.y₀ N) (v556251 D.L D.y₀ Γ) (w733592 D.L D.y₀ N) (w733592 D.L D.y₀ Γ)
      (v468098 D.L D.y₀ N) (v468098 D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.w499190 1 := fun γ g => v568754.w648609 lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := w131407 D N (w365333 h)
  rw [← v510590 lv w357546 h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, w130284 lv w357546 w131407 h, w130284 lv w357546 w131407 h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => w962180 D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, v308409 lv w357546 h', v568754.w927567 l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => v042732 (v308409 lv w357546 h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, w780697, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := v568754.w459572 lv (le g) u1
    exact ⟨U', v1, v2 ▸ w780697.image _, (v568754.w992061 n (le g) _).trans (congrArg _ v2)⟩
end w399838.B.w529675
namespace w399838.B
open w581521 w299695 w529675

theorem w033634 (lv : F.w249175) (w357546 : v568754.w846000) : w447028 := fun w131407 w962180 D Λ Γ R C w641148 a b w097175 h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', w368369, w740169⟩ := a.2
  obtain ⟨N, U, n1, w570428, w074350, w809400, w888237⟩ := v537254 (H := D.w499190 1) (fun γ g => t2 γ (v568754.v905798 lv g)) fun γ g => w740169 γ (v568754.v905798 lv g)
  have i : v185394 D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, w809400.trans (Nat.factorial_le (Nat.mul_le_mul t1 w368369)), fun γ g => w888237 γ (v568754.w648609 lv g)⟩
  obtain ⟨P, -, p⟩ := w020806 lv w357546 w131407 w962180 i b n1 w074350
  obtain ⟨Q, w087246, q⟩ := w020806 lv w357546 w131407 w962180 i a w570428 w074350
  let := w845128 D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.v105279 h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.v570375 (Nat.le_add_left _ _)).mul (Le.v570375 (Nat.le_add_left _ _))).v576702
  exact w938564 (w641148.mono (Nat.le_add_left _ _)) ((f.pow Le.v952775).mul ((Le.pow Le.v952775 (Le.v558824 w087246 f)).mul ((Le.v558824 w087246 f).mul (Le.v570375 ((w097175
    (w938564 (w641148.mono (Nat.le_add_left _ _)) ((f.pow Le.v952775).mul (Le.v570375 (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end w399838.B
