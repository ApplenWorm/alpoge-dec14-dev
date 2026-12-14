module

public import P.M46071
public import P.M88916
public import P.M08779
public import P.M32475
public import P.M00541

@[expose] public section

namespace w920300

open scoped Classical

open Module

namespace w511387

variable {G : Type*} [Group G] [Fintype G]

noncomputable def w109845 (H : Subgroup G) (g : G) : ℤ :=
  ((w227504 H g).choose : ℤ)

theorem w312243 (H : Subgroup G) (g : G) : ((w109845 H g : ℤ) : ℂ) = w780900 H 1 g := by
  rw [w109845, Int.cast_natCast]
  exact (w227504 H g).choose_spec.symm

def w083519 (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, w247239 H ∧ f = w109845 H}

theorem w279249 {H L : Subgroup G} (hH : w247239 H) (hL : L ≤ H) :
    w247239 L :=
  w247239.v736119 (hH.v019644 (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem w189184 {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, w247239 (L i)) : (∑ i, w109845 (L i)) ∈ AddSubgroup.closure (w083519 G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem w394143 {a b : G → ℤ} (ha : a ∈ w083519 G) (hb : b ∈ w083519 G) :
    a * b ∈ AddSubgroup.closure (w083519 G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, w226872, w728137⟩ := w188551 H K
  have key : w109845 H * w109845 K = ∑ i, w109845 (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, w312243]
    exact w728137 g
  rw [key]
  exact w189184 L fun i => w279249 hH (w226872 i)

theorem w353417 {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (w083519 G))
    (hb : b ∈ AddSubgroup.closure (w083519 G)) : a * b ∈ AddSubgroup.closure (w083519 G) := by
  have hgen : ∀ x ∈ w083519 G, ∀ y ∈ AddSubgroup.closure (w083519 G),
      x * y ∈ AddSubgroup.closure (w083519 G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact w394143 hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem w409748 : (1 : G → ℤ) ∈ AddSubgroup.closure (w083519 G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    w207177 (AddSubgroup.closure (w083519 G)) (fun a ha b hb => w353417 ha hb) h1
  obtain ⟨H, m, hH, hm, w527694⟩ := w890479 x p hp
  have hmem : w109845 H ∈ AddSubgroup.closure (w083519 G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have w107972 : w109845 H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [w312243, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [w107972] at hpx
  exact w527694 (Int.natCast_dvd_natCast.mp hpx)

theorem w136597 {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (w083519 G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, w247239 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * w780900 (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [w312243]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end w511387

theorem w354272 (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, w247239 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * w780900 (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    w511387.w136597 (w511387.w409748 (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end w920300
