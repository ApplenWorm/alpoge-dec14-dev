import P.M22998
set_option autoImplicit false
namespace v805736.w446365
open Matrix Set v805736.w693728 v805736.w473844 v805736.w199456
open w810138 (w300491 v460876 Lie v232593 w499241 w006465 w457948 v804134 w059429 w500648)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w535043 (g : ℕ) : Countable (Lie g) := by
  have : Countable (v460876 g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (v460876 g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (v460876 g ℚ) => Submodule.span ℚ (s : Set (v460876 g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem w379032 (o : Top.w409063) (hF : w810138.w666576) (H : w190024.w947202) (mod : w810138.v824674) (p2 : w810138.F.w260135) (del : w351696) (cl : w473844) (dom : w390190)
    (main : v690086) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) (j : G → w300491 g → ℂ) (w : ℕ)
    (d : w194980 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : w810138.F.w937705 (v232593 𝔥) (w382262 𝔥 a j w Λ) ∧
    ∀ τ ∈ v232593 𝔥, w924622 (v232593 𝔥) (w382262 𝔥 a j w Λ) (w733592 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (w457948 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).v873474 (Top.w370779 o.l1 o.w079641 del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := v918387 st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨w685942, w902116⟩ := v105279 (D := v232593 𝔥) (S := w059429 (w006465 g M) (v232593 𝔥)) (𝓕' := w382262 𝔥 a j w ⊤) o.n1 hN
    (w786290 p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, v834731.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, w199456.w674475 _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    w654703 w298831 fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := v738330 d P.w831843 P.fin
  have n := c.w318652 w685942 (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := w535043 g
  have w624511 : w810138.F.w755641 (v232593 𝔥) (w382262 𝔥 a j w Λ₀) (w733592 𝔥 a Λ₀) := v540313 (c.gen o.n1 n w902116)
    ((countable_range fun 𝔨 : Lie g => v609327 a Λ₀ (v232593 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, w456038, ⟨x, w475049⟩, rfl⟩
      obtain ⟨w395336, w747348, w583709⟩ := (o.w811016 g x).1 𝔨 w475049
      obtain ⟨w462446, w810668, -⟩ := (o.w811016 g x).2.1 w395336 w747348
      have w623347 := Top.w339806 w456038
      rw [← w583709, w810668] at w623347 ⊢
      exact w573453 hF H st P w462446 w623347) fun p u => by
      obtain ⟨m1, w066881⟩ := (o.w285968 g).2.2.2.2 p u.1
      have w894543 : ∀ 𝔨 : Lie g, p ∈ v232593 𝔨 → v804134 p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        w066881 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have w258653 := (((o.w811016 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨v609327 a Λ₀ (v232593 (v804134 p)), ⟨⟨_, w894543 𝔥 u, ⟨p, w258653⟩, rfl⟩, 1, one_mem _, p, w258653, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, w456038, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨w395336, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 w456038
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.w339806 (w894543 w395336 (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (w487337 d _ _ (Top.w339806 w456038 t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => w890270 d dom P.w831843 h γ) (w927567 d le_top) w624511 (zp τ₀ t₀).2.1
  obtain ⟨w087246, w105579, w358612, w862949, w343697⟩ := o.q _ G a Λ (v232593 𝔥) (w382262 𝔥 a j w Λ₀) (w382262 𝔥 a j w Λ) _ (w733592 𝔥 a Λ) n
    (w714120 d Λ) (fun W h => ⟨(c.w590779 W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (w769968 d P.w831843 P.fin le) (fun S h γ _ => w890270 d dom P.w831843 h γ) (w927567 d le) w624511
  have hu : ∀ W, v954721 (fun p q => ∃ γ ∈ Λ, q = a γ p) W = v609327 a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨w087246, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((w769968 d P.w831843 P.fin le W).1 h).2, w862949.1, ?_, w862949.2⟩,
    w343697 op, o.w570428 _ _ _ _ w087246 w862949 (w343697 op)⟩⟩
  · obtain ⟨w747348, w583709, -⟩ := (o.w811016 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← w309285 d le s, ← w583709]
    exact w105579 _ (w573453 hF H st P w747348 (w583709.le.trans s))
  · rw [show v043199 _ _ _ = _ from w358612.trans
      (w221617 c.cl o.n1 n c.act c.w590779 (w212374 c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end v805736.w446365
