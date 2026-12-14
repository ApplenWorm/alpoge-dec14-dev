import P.M57609
import P.M21864
import P.M89446
import P.M19940

open scoped NNReal
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem v410400 (j s : B → ℕ) : Fintype.card (w720778 p j s) =
    {I : w560388.w846893.v174850 (w088082 j) |
      ∀ β, w560388.w846893.w731930 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem w094161 (j s : B → ℕ) : 0 < Fintype.card (w720778 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [w560388.w846893.w731930]⟩⟩

private theorem w841902 {K : Type} [Field K] {M : w322504.{0} K} {ι : Type}
    (G : w420888 M ι) {S : M.Sub Unit} (hS : G.v897839 S) (H : Set ι) : S.v945542 (G.v780494 H) ≤ S := by
  classical
  unfold w420888.v780494 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.v945542 f ≤ S)
    (fun f g hf hg => (Sub.w588601 f g S).trans (sup_le hf hg))
    ((Sub.w661116 S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.w661116 S).trans_le bot_le

theorem w298438 : w986717 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, w373745⟩ := w885466 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← v410400 j s, ← v410400 j fun β => s β + c * p ^ j β] at w373745
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (w720778 p j s) := Nat.cast_pos.2 (w094161 j s)
  obtain ⟨C⟩ := w855205 w s
  obtain ⟨Z⟩ : Nonempty (w921888.w156643 C.𝕄 (Fintype.card (w720778 p j s) : ℝ)⁻¹) :=
    w921888.w931817 C.𝕄 (Fintype.card (w720778 p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (w094161 j s).ne'))
  obtain ⟨a, ha⟩ := w921888.w237794 C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.v451103 S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.v451103
            lift_top := Z.v377980
            length := fun S => ⟨?_, ?_⟩
            w582376 := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : w720778 p j s → w720778 p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.w442007 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ w553964 S := ENNReal.toReal_nonneg
    refine (Z.w534050 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 w373745) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.w454723, w921888.w881665]
    exact w841902 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.w575121 bound d).trans
      (mono (w.G.w020777 fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.w380272 bound H).trans (a.G.w020777 fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.w702029 _).monotone_l (w.G.w020777 fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end w439130.w873140
