module

public import P.M87874
public import P.M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w898840
open w919496 v747052 w322504
open OrderDual (ofDual toDual)
universe u

@[reducible] private def w866600 (L : Type*) [Lattice L] [w919496 L] : w919496 Lᵒᵈ where
  val a := -val (ofDual a)
  w391512 a b := by
    rw [← neg_add, ← neg_add, ← w919496.w391512 (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (w919496.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := w919496.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := w919496.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L'] {P : L → L' → Prop}

theorem w959248 (iso : ∀ {a a' b b'}, P a a' → P b b' → v560712 a' b' = v560712 a b)
    (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => v560712 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => w919496.w678893 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w919496.w645728 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [w919496.w654087 (b m) a (b n), w919496.w640794 (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => v560712 (b' n) c + v560712 a (b n) + v560712 a x)
    (by simpa using (hc.add hda).add_const (v560712 a x)) fun n => ?_⟩
  linarith [w919496.w654087 c (b' n) x', w919496.w654087 (b n) a x, w919496.w640794 c (b' n),
    w919496.w640794 (b n) a, iso (hP n) hx]

theorem w494758 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := w866600 L
  let _ := w866600 L'
  obtain ⟨f, hfP, hfv, w945661⟩ := w919496.v230108 (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => w945661 (toDual a) (toDual b)⟩
  have w573381 : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => w919496.w088851
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), w573381⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [w919496.w391512 (g a) (g b), w919496.w391512 a b, w573381 a, w573381 b, w573381 (a ⊔ b), w573381 (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : w322504.{u} R}

theorem w114372 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    w553964 (B.v663963 t : N.Sub ι) =
      w553964 (⊤ : N.Sub ι) + w553964 B - w553964 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := w322504.w361357 t (B.v663963 t : N.Sub ι)
  have h2 := w322504.w361357 t (⊤ : N.Sub ι)
  rw [v747052.Sub.v116500, inf_of_le_right (v747052.Sub.v698166 t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [w322504.w863387 ((⊤ : N.Sub ι).map t) B]

theorem w605756 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (w825228 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → w553964 A' = w553964 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ v510590 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.tov747052.Hom N'.tov747052, w289513 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, w573381⟩ := w494758 (P := P ι) (fun h => by simpa [w230914] using w825228 h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), w694147.w974805 ((w573381 ⊥).trans ((w230914 _).trans w322504.w629957)).le⟩,
      hP, w573381⟩
  choose F hP w573381 using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, w553964 (F ι A) = w553964 A := fun ι _ A => by
    simpa [w230914] using w573381 ι A
  have w428092 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => w919496.w456796 (dense _)
    (fun A B => (w919496.w446086 (OrderHomClass.mono _) (w573381 _) _ _).trans (w322504.w922967 t A B))
    (fun A B => (w322504.w922967 t _ _).trans (w919496.w446086 (OrderHomClass.mono _) (w573381 _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.v663963 t) = (F κ B).v663963 t := fun t B => by
    refine w322504.w481802 ((v747052.Sub.v870348 t _).trans ?_) (le_of_eq ?_)
    · rw [← w428092]; exact v747052.Sub.v698166 t (OrderHomClass.mono _ (v747052.Sub.v142627 t B))
    · rw [hlg, w114372, w114372, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, w428092,
      TopHomClass.map_top]
  exact ⟨⟨F, w428092, hcomap⟩, hlg, hP⟩

end w357961.w898840
