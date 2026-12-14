import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.Ab
open Filter Topology Matrix

theorem w418327 {ι : Type} [Fintype ι] {x z : Option ι → ℂ} (x1 : x none = 1) (w617143 : z none = 1) :
    ∃ c, c ⬝ᵥ x ≠ 0 ∧ (x ≠ z → c ⬝ᵥ z = 0) := by
  classical
  by_cases e : x = z
  · exact ⟨Pi.single none 1, by simp [x1], fun m => (m e).elim⟩
  · obtain ⟨o, e⟩ := Function.ne_iff.1 e
    exact ⟨Pi.single o 1 - Pi.single none (z o), by simp [x1, sub_ne_zero.2 e], fun _ => by simp [w617143]⟩
theorem w287016 {B T ι : Type} [Fintype B] [Fintype T] [DecidableEq T] [Fintype ι] (c : T → ι → ℂ) (x : B → ι → ℂ) :
    ∑ β, ∏ t, c t ⬝ᵥ x β = ∑ w : T → ι, (∏ t, c t (w t)) * ∑ β, ∏ t, x β (w t) := by
  simp only [dotProduct, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_comm
theorem w664351 {B ι : Type} [Fintype B] [Fintype ι] (a b : B → Option ι → ℂ) (a1 : ∀ β, a β none = 1) (w747348 : ∀ β, b β none = 1)
    (h : ∀ w : B ⊕ B → Option ι, ∑ β, ∏ t, a β (w t) = ∑ β, ∏ t, b β (w t)) (β₀ : B) : ∃ γ, a β₀ = b γ := by
  classical
  by_contra n
  choose c c1 c2 using fun t : B ⊕ B => w418327 (z := Sum.elim a b t) (a1 β₀) (by cases t <;> simp [a1, w747348])
  have z : ∑ β, ∏ t, c t ⬝ᵥ a β = 0 := ((w287016 c a).trans ((Finset.sum_congr rfl fun w _ => congrArg _ (h w)).trans
    (w287016 c b).symm)).trans (Finset.sum_eq_zero fun β _ => Finset.prod_eq_zero (Finset.mem_univ (.inr β))
      (c2 (.inr β) fun e => n ⟨β, e⟩))
  have e : ∀ β, ∏ t, c t ⬝ᵥ a β = (if a β₀ = a β then 1 else 0 : ℕ) * ∏ t, c t ⬝ᵥ a β₀ := fun β => by
    split_ifs with e
    · rw [e, Nat.cast_one, one_mul]
    · rw [Nat.cast_zero, zero_mul]; exact Finset.prod_eq_zero (Finset.mem_univ (.inl β)) (c2 (.inl β) e)
  rw [Finset.sum_congr rfl fun β _ => e β, ← Finset.sum_mul, ← Nat.cast_sum] at z
  have := Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 ((mul_eq_zero.1 z).resolve_right
    (Finset.prod_ne_zero_iff.2 fun t _ => c1 t))) β₀ (Finset.mem_univ _)
  rw [if_pos rfl] at this
  exact one_ne_zero this

variable {A Y : Type} [TopologicalSpace A] (S : Set A) (w161820 : A → (A → Y) → Prop)
def w862183 : Type := {e : Σ x : S, Germ (𝓝[S] x.1) Y // ∃ g, w161820 e.1 g ∧ ↑g = e.2}
variable {S w161820}
def w862183.mk (x : S) (g : A → Y) (h : w161820 x g) : w862183 S w161820 := ⟨⟨x, ↑g⟩, g, h, rfl⟩
instance : TopologicalSpace (w862183 S w161820) where
  IsOpen W := ∀ x g h, w862183.mk x g h ∈ W → ∀ᶠ z : S in 𝓝 x, ∀ h', w862183.mk z g h' ∈ W
  isOpen_univ _ _ _ _ := .of_forall fun _ _ => trivial
  isOpen_inter _ _ a b x g h m := ((a x g h m.1).and (b x g h m.2)).mono fun _ e h' => ⟨e.1 h', e.2 h'⟩
  isOpen_sUnion _ a x g h := fun ⟨W, m, e⟩ => (a W m x g h e).mono fun _ e h' => ⟨W, m, e h'⟩
theorem w606434 (x : S) {p : A → Prop} : (∀ᶠ z in 𝓝[S] x.1, p z) ↔ ∀ᶠ z : S in 𝓝 x, p z := by
  rw [← map_nhds_subtype_val, eventually_map]
theorem w862183.v847465 (g : A → Y) : IsOpen {e : w862183 S w161820 | ↑g = e.1.2} := fun x _ _ m =>
  ((w606434 x).1 (eventually_eventually_nhdsWithin.2 (Germ.coe_eq.1 m))).mono fun _ e _ => Germ.coe_eq.2 e
theorem w862183.w130284 : Continuous fun e : w862183 S w161820 => e.1.1 := ⟨fun _ o _ _ _ m => (o.eventually_mem m).mono fun _ e _ => e⟩

theorem mono {B : Type} [Nonempty B] [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (cg : ∀ x ∈ S, ∀ g g', w161820 x g → g =ᶠ[𝓝[S] x] g' → w161820 x g')
    (lc : ∀ x₀ ∈ S, ∃ g : B → A → Y, ∀ᶠ x in 𝓝[S] x₀, (∀ b, w161820 x (g b)) ∧ ∀ h, w161820 x h → ∃! b, g b =ᶠ[𝓝[S] x] h)
    {x₀ : A} (h₀ : x₀ ∈ S) {g₀ : A → Y} (a : w161820 x₀ g₀) : ∃ g, g₀ =ᶠ[𝓝[S] x₀] g ∧ ∀ x ∈ S, w161820 x g := by
  classical
  have w511153 : IsCoveringMap fun e : w862183 S w161820 => e.1.1 := fun x => by
    obtain ⟨g, h⟩ := lc x x.2
    obtain ⟨V, h, o, m⟩ := eventually_nhds_iff.1 ((w606434 x).1 h)
    let : TopologicalSpace B := ⊥
    have : DiscreteTopology B := ⟨rfl⟩
    have : Nonempty (S → w862183 S w161820) := ⟨fun _ => .mk ⟨x₀, h₀⟩ g₀ a⟩
    refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun e : w862183 S w161820 => e.1.1)
      (fun b => {e | e.1.1 ∈ V ∧ ↑(g b) = e.1.2}) V o ?_ ?_ ?_ ?_ ?_) m).to_isEvenlyCovered_preimage
    · exact fun b W s => ⟨fun w => (w.preimage w862183.w130284).inter ((o.preimage w862183.w130284).inter (w862183.v847465 _)), fun w =>
        isOpen_iff_mem_nhds.2 fun z e => ((w z (g b) ((h z (s e)).1 b) ⟨e, s e, rfl⟩).and (o.eventually_mem (s e))).mono
          fun u e => (e.1 ((h u e.2).1 b)).1⟩
    · rintro b ⟨⟨z, u⟩, p⟩ ⟨-, e⟩ ⟨⟨z', u'⟩, p'⟩ ⟨-, e'⟩ (rfl : z = z')
      exact Subtype.ext (congrArg (Sigma.mk z) (Eq.trans (Eq.symm e) e'))
    · exact fun b z e => ⟨.mk z (g b) ((h z e).1 b), ⟨e, rfl⟩, rfl⟩
    · exact fun b b' n => Set.disjoint_left.2 fun e p p' => n (((h _ p.1).2 _ ((h _ p.1).1 b')).unique
        (Germ.coe_eq.1 (p.2.trans p'.2.symm)) EventuallyEq.rfl)
    · intro z e
      obtain ⟨u, p, r⟩ := z.2
      obtain ⟨b, q, -⟩ := (h _ e).2 u p
      exact Set.mem_iUnion.2 ⟨b, e, (Germ.coe_eq.2 q).trans r⟩
  obtain ⟨F, ⟨w085608, f1⟩, -⟩ := w511153.existsUnique_continuousMap_lifts (.id S) ⟨x₀, h₀⟩ (.mk ⟨x₀, h₀⟩ g₀ a) rfl
  have f1 : ∀ x, (F x).1.1 = x := congrFun f1
  choose u u1 w780697 using fun x => (F x).2
  have key : ∀ (x : S) (g : A → Y), ↑g = (F x).1.2 → g =ᶠ[𝓝[S] x.1] fun z => if h : z ∈ S then u ⟨z, h⟩ z else g₀ z := fun x g e =>
    (w606434 x).2 ((((w862183.v847465 g).preimage F.continuous).eventually_mem e).mono fun z e => by
      have := (Germ.coe_eq.1 (Eq.trans e (w780697 z).symm)).self_of_nhdsWithin (F z).1.1.2
      rw [f1] at this
      exact this.trans (dif_pos (t := fun h => u ⟨z, h⟩ z) z.2).symm)
  exact ⟨_, key ⟨x₀, h₀⟩ g₀ (by rw [w085608]; rfl), fun x m => cg x m _ _ ((congrArg (fun z : S => w161820 z (u ⟨x, m⟩)) (f1 _)).mp (u1 _))
    (key ⟨x, m⟩ _ (w780697 _))⟩

end w581521.w240050.Ab
