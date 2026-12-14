module

public import P.M87874
public import P.M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w898840
open w919496 v747052 w322504
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L'] {P : L → L' → Prop}

theorem w959248 (iso : ∀ {a a' b b'}, P a a' → P b b' → v560712 a' b' = v560712 a b)
    (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose b hb w305471 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w645728 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [w654087 (b m) a (b n), w640794 (b m) a, w305471 m, w305471 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (v560712 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, w654087 c (b' n) x', w640794 c (b' n), w654087 (b n) a x, w640794 (b n) a, w305471 n]

theorem w494758 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → v560712 a' b' = v560712 a b := fun {a a' b b'} ha hb => by
    simp only [v560712]
    linarith [w391512 a b, w391512 a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using w959248 iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    w015167 (le_antisymm ((hf a a a' h).trans_eq (w445792 a)) (w678893 _ _))
  have w994276 : ∀ a b, v560712 (f a) (f b) ≤ v560712 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense b (ε / 2) (half_pos hε)
    linarith [w654087 (f a) x' (f b), w640794 x' (f b), hf a x x' hx, hf b x x' hx, w654087 a b x]
  have w107972 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (w318761 (f a) x')
    have h₂ := abs_le.1 (w318761 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine w456796 dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (w994276 _ _).trans (w886451 ..)) (fun _ _ => (w886451 ..).trans (w994276 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine w456796 dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (w994276 _ _).trans (w886451 ..)) (fun _ _ => (w886451 ..).trans (w994276 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => w088851 (mono.map_inf_le a b) ?_⟩, ext, w107972⟩
  have h := w391512 (f a) (f b)
  rw [← hsup, w107972, w107972, w107972] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [w107972 (a ⊓ b), w391512 a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : w322504.{u} R}

theorem w114372 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    w553964 (B.v663963 t : N.Sub ι) = w553964 (⊤ : N.Sub ι) + w553964 B - w553964 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [w462199 le_sup_right, w462199 le_top] at e
  linarith

theorem w605756 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (w825228 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → w553964 A' = w553964 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ v510590 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.tov747052.Hom N'.tov747052, w289513 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    w494758 (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) w825228 sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), w553964 (f ι A) = w553964 A := hlg
  have w994276 : ∀ ι [Fintype ι] (A B : N.Sub ι), v560712 (f ι A) (f ι B) ≤ v560712 A B := fun ι _ =>
    w446086 (OrderHomClass.mono (f ι)) (hlg ι)
  have w428092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine w456796 (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (w994276 κ (A.map t) (B.map t)).trans (w922967 t A B)
    · exact (w922967 t (f ι A) (f ι B)).trans (w994276 ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => w694147.w974805 ((hlg ι ⊥).trans w629957).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.v663963 t) = (f κ B).v663963 t := fun {ι κ} _ _ t B => by
    refine w481802 (Sub.w122697.1 ?_) (le_of_eq ?_)
    · rw [← w428092]
      exact OrderHomClass.mono (f κ) (Sub.v142627 t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← w428092]
        exact SupHomClass.map_sup (f κ) _ B
      rw [w114372, ← e, ← htop, hlg, hlg, hlg, hlg, w114372]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, w428092, hcomap⟩, hlg, ext⟩

end w357961.w898840
