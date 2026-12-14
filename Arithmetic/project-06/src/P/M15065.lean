module

public import P.M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961

namespace w919496
variable {L L' L'' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L'] [Lattice L''] [w919496 L'']

theorem w773081 {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : v560712 (f a) (f b) ≤ v560712 a b :=
  (sub_le_sub (w472769 (hf.le_map_sup a b)) (w472769 (hf.map_inf_le a b))).trans (w573381 _ _ inf_le_sup)

theorem w456796 {s : Set L} (dense : ∀ a, a ∈ v510590 s) {f g : L → L'} (hf : ∀ a b, v560712 (f a) (f b) ≤ v560712 a b)
    (hg : ∀ a b, v560712 (g a) (g b) ≤ v560712 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine w015167 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w678893 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := w654087 (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, w640794] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'})
include val_eq inf

theorem w567535 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : v560712 a' b' = v560712 a b := by
  rw [w080976, w080976, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem w959248 (a : L) : ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose b hb w305471 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w645728 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [w567535 val_eq inf (hb' m) (hb' n)]
    linarith [w654087 (b m) a (b n), w640794 (b m) a, w305471 m, w305471 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (v560712 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := w567535 val_eq inf (hb' n) hx
  linarith [w654087 c (b' n) x', w640794 c (b' n), w654087 (b n) a x, w640794 (b n) a, w305471 n]

theorem v230108 : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using w959248 val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    w015167 (le_antisymm ((hf a a a' h).trans_eq (w445792 a)) (w678893 _ _))
  have w994276 : ∀ a b, v560712 (f a) (f b) ≤ v560712 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense b (ε / 2) (half_pos hε)
    linarith [w654087 (f a) x' (f b), w640794 x' (f b), hf a x x' hx, hf b x x' hx, w654087 a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (w318761 (f a) x')
    have h₂ := abs_le.1 (w318761 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine w456796 dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (w994276 _ _).trans (w899867 ..)) (fun _ _ => (w899867 ..).trans (w994276 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine w456796 dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (w994276 _ _).trans (w899867 ..)) (fun _ _ => (w899867 ..).trans (w994276 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end w919496

end w357961
