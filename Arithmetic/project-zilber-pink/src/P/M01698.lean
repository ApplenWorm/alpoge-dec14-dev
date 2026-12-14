import P.M85025
import P.M15673
import P.M29868
import P.M29069

set_option autoImplicit false
noncomputable section
namespace w837530.w736679
open Matrix w581521 w175273 Set
open w175273.w892357 (w668408 w496948 v460018 w240665 w060384 w228768)
open w228282.v542856 (w042137 w418514 w906773)
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem w163321 (𝔥 : w810138.Lie (g + r)) : w228282.v482476 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem w587595 : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def w220675 (e : v200799 D μ₀ r B 𝔲) : v200799 D.v906890 μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨w587595, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (w163321 ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.w059037, e.inj, e.pt, e.col, e.w502884⟩

variable {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ}
theorem sound (a : w481439) (t : w432984) (l1 : w436873) (lm : w779333 B r M θ) : w810138.F.w755641 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w060384 M ⊥) := by
  obtain ⟨𝒯, w457948⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @w175273.v568754.w361913
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (w810138.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (w810138.v460876 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (w810138.v460876 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine v805736.w446365.v540313 (fun V v _ => w581521.v286093.w660881 a.G.f.w508321 w457948 v) ((countable_range fun l : B.L r => w892357.w059429 M {z | w668408 l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ w587595 p u).1; ⟨_, ⟨⟨_, p, w, w163321 _, rfl⟩, w175273.w884074 ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := w915989.w695619 a t l1 lm.w499190.2.1 h m
    exact w915989.w573963 a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((w915989.w208748 (w625678 a k.1 (w163321 _)) p).trans k.2)

theorem w741975 (a : w481439) (t : w432984) (l1 : w436873) (w377185 : w390190) : w232756 := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, w894543, -⟩, ⟨𝒯, w457948⟩, sep, -⟩ := lm
  beta_reduce
  generalize w228768 (w228282.co M) θ = Θ at s0 w457948 sep ⊢
  obtain ⟨-, -, d3, w485701⟩ := w377185 n D.v906890 μ₀ p g r B ⊥ (w220675 e)
  have m : ∀ μ ∈ w175273.v202846 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have w855738 : ∀ μ ∈ w175273.v202846 D μ₀, ∀ μ' ∈ w175273.v202846 D μ₀, w810138.w478944 (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.v906890 Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have w415444 : ∀ W ⊆ w175273.v202846 D μ₀, v609327 (B.X r) Θ e.σ W = w892357.w059429 M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => w175273.w253176 (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (w228282.w822929 a.l u) δ (w234091.w912113 w894543 v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ w175273.v202846 D μ₀ → w810138.F.v556251 (B.X r) (w357546 Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → v609327 (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (w418514 c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, w175273.v568754.w329807 D.v906890 U → (w175273.v232593 D.v906890 μ₀ U).Nonempty → w060384 M ⊥ (v609327 (B.X r) Θ e.σ (w175273.v232593 D.v906890 μ₀ U)) ∧
      v609327 (B.X r) Θ e.σ (w228282.v954721 (Eqv D.v906890 Γ) (w175273.v232593 D.v906890 μ₀ U)) = v609327 (B.X r) Θ e.σ (w175273.v232593 D.v906890 μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : w060384 M ⊥ (v609327 (B.X r) Θ e.σ (w175273.v232593 D.v906890 μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, w163321 _,
      (w415444 (w175273.v232593 D.v906890 μ₀ U) fun _ x => x.1).trans (congrArg (w892357.w059429 M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : w228282.v954721 (Eqv D.v906890 Γ) (w175273.v232593 D.v906890 μ₀ U) ⊆ w175273.v202846 D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := w413230.1 w
      exact w175273.v568754.w509195.v509008 (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (w855738 _ q.1.1 _ (c v)).2 q.2⟩)
      (w204465 fun x v => ⟨x, v, w175273.v568754.w056879 x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (w855738 μ u μ' v).trans w413230, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [w415444 V (w042137 (w672707 (D := D.v906890) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @w175273.v568754.w361913
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := w581521.v286093.w660881 a.G.f.w508321 w457948 (𝒞 := (fun U => v609327 (B.X r) Θ e.σ (w175273.v232593 D.v906890 μ₀ U)) ''
      {U | w175273.v568754.w329807 D.v906890 U ∧ (w175273.v232593 D.v906890 μ₀ U).Nonempty ∧ ∀ x ∈ w175273.v232593 D.v906890 μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (w418514 c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := w915989.w695619 a t l1 w894543 h i
        obtain ⟨U, u, u', k⟩ := w485701 l' x v w.1 (w163321 _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := w175273.v232593 D.v906890 μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end w837530.w736679
