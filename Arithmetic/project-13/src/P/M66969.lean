import P.M70266

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802.v468098
open w357961 w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}
variable [K : w652976]

variable [W.IsDense] {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
  {u Φ : W.M.F}
include h hG
theorem w977758.v225764 (hΦ : w977758 O η' l' u Φ) : Φ ⊞₂ w452652 η' l' • G.up (j + 1) (w694725 p j 2) =
    w687699 _ w509575 (w598421 p j 1 2) • Φ ⊞₂ w452652 η' l' • G.up (j + 1) (w694725 p j 1) := by
  have s₀ : v099498 (w598421 p j 1 2) 0 = v663444 0 := w860378 1 2 0
  have s₁ : v099498 (w598421 p j 1 2) 1 = v663444 2 := w860378 1 2 1
  obtain ⟨m, w779923, -⟩ := hΦ.move h hG (w598421 p j 1 2)
  have m' := w685684.w314685 (w685684.v657442 h hG (w493899 (g' := 1) s₀ s₁) m)
  have cone := (w536074 h hG (1 : w234091 p j)).1
  have mG := fun a => cone.smul (w452652 η' l') _ (w142192 h hG O 1 a)
  have w130028 := fun a => O.Z.w338977.cone.smul (w452652 η' l') _ (O.w223809 h hG (w140190 a))
  have w806917 := fun a b => O.Z.w338977.cone.smul (w452652 η' l') _
      (w102173 O h hG (w140190 a) (w140190 b))
  have V : ∀ a b c, (O.G' (v663444 a) ⊞₂ O.G' (v663444 b)) ⊞₂ O.G' (v663444 c) =
      O.w779923 ((G.up (j + 1) (w694725 p j a) ⊞₂ G.up (j + 1) (w694725 p j b)) ⊞₂ G.up (j + 1) (w694725 p j c)) :=
          fun a b c => by
    have mem := w142192 h hG O 1
    exact ((w526243 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (w526243 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := w250976.1
      (w000708.comp (w546029 (Equiv.prodAssoc _ _ _)) :
    w369767 (v908891 (w694725 p j 0) (w835325 p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (w408906 ind (y := y) (y' := y') ((w231176 h hG).w252960 _ u₀)
        ((w231176 h hG).eqv.v062926 u₀) hy hy').2
  have f₁ := ((w231176 h hG).eqv.v062926 (w288083 1).w405995).mono (w918754 _ (w694725 p j 2))
  have f₂ := ((w231176 h hG).eqv.v062926 (w288083 2).w405995).mono (w240671 (w694725 p j 1) _)
  refine dist_eq_zero.1 ((w526243 h hG O.T (cone.box _ (w685684.w314685 hΦ.w144888) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(w526243 h hG O.T (w685684.w314685 hΦ.w144888) (mG 2)).2.1, (w526243 h hG O.T m' (mG 1)).2.1, O.T.w827884,
      O.T.w827884,
    dist_eq_zero]
  change O.w779923 _ ⊞₂ _ • O.G' (v663444 2) = O.w779923 _ ⊞₂ _ • O.G' (v663444 1)
  rw [hΦ.w779923, w779923, s₀, s₁, w549718, w549718, w354719 (w107884 η' l') (w806917 0 1) (w130028 2) (w140190 0),
    w354719 (w107884 η' l') (w806917 0 2) (w130028 1) (w140190 0), ← w658576, ← w658576, V, V,
        ← assoc f₁ f₂,
    ← assoc f₂ f₁, w661912 (G.up _ (w694725 p j 1))]

theorem w977758.split (hΦ : w977758 O η' l' u Φ) : Φ =
    w452652 η' l' • G.up (j + 1) (w694725 p j 1) ⊞₂ w831599 (w694725 p j 0) Φ := by
  have fix := hΦ.v062926 h hG
  have w043592 := w238697 (w231176 h hG) (w452652 η' l')
  have t₀ : w205776 (w687699 _ w509575 (w598421 p j 1 2)) (w694725 p j 0) = w694725 p j 0 :=
      (w574996 _ _).trans (congrArg w864189 (w860378 1 2 0))
  have t₁ : w205776 (w687699 _ w509575 (w598421 p j 1 2)) (w694725 p j 1) = w694725 p j 2 :=
      (w574996 _ _).trans (congrArg w864189 (w860378 1 2 1))
  have fix' : v050344 (w835325 p j 0 2) (w687699 _ w509575 (w598421 p j 1 2) • Φ) := by
    rw [w835325, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (w831599 (w835325 p j 0 1)) (hΦ.v225764 h hG)
  have cone := w140289 (X := W.M.F) (w835325 p j 0 1)
  rw [w661912, w661912 (_ • Φ), w106827 (w250976.1 w000708).2.2.symm
      (fun _ _ e => e)
      (w043592.w252960 _ (w288083 2).w405995) (w043592.eqv.v062926 (w288083 2).w405995) fix, w831599,
          w999090 (cone.1.w014900 cone.2) fix,
    w542026 (Z := w835325 p j 0 1) (Z' := w835325 p j 1 0) (w733382 _ Prod.swap)
        (w733382 _ Prod.swap),
    w680648 (w250976.1 (w173688 w000708)).2.2 (w918754 _ _)
        (w043592.w252960 _ (w288083 1).w405995)
      (w043592.eqv.v062926 (w288083 1).w405995) fix'] at e
  have keep := w622988 (w687699 _ w509575 (w598421 p j 1 2)) (w694725 p j 0) Φ
  have f₀ : v050344 (w694725 p j 0) (w831599 (w694725 p j 0) Φ) := (w304560 (w140289 _).1 (w140289 _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem w977758.lift (hΦ : w977758 O η' l' u Φ) (h' : w080701.w478944 p η' l') {a a' : ℝ → ℝ≥0}
    (hu : w569116 O (v395425 p l') a a' u) :
    O.Lift (w452652 η' l') (v034202 η' l') (w963006 (w694725 p j 0) (w831599 (w694725 p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := w831599 (w694725 p j 0) Φ
  have hψ := w107884 (p := p) η' l'
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 g₀.w405995
  have f₀ : v050344 (w694725 p j 0) q₀ := (w304560 (w140289 _).1 (w140289 _).2 Φ).1
  obtain ⟨eqv, w736511⟩ := w621449 u₀ f₀
  set q := w963006 (w694725 p j 0) q₀
  have w043592 := w238697 (w231176 h hG) (w452652 η' l')
  have n₀ : w521195 q₀ := by
    rw [w999140, ← (w025576 ind.symm (w043592.w252960 _ u₁) (w043592.eqv.v062926 u₁) f₀).1, ← split, ← w999140]
    exact hΦ.w252960
  have w228972 : w762319 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := w080701.w352282.w855205 u₀ hL
    rw [← eqv g _ u₀, w736511]
    exact n₀.g g⟩
  have w403448 := O.w223809 h hG (w140190 (p := p) (j := j) 0)
  have w117510 : ∀ L, w369767 L → w530770 (q L) (G.up (j + 1) L) = w452652 η' l' * (j * v489123 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := w080701.w352282.w855205 u₀ hL
    rw [← eqv g _ u₀, ← (w231176 h hG).eqv g _ u₀, w446982, w736511,
      ← w437832 ind.symm (w043592.w252960 _ u₁) (w043592.eqv.v062926 u₁) f₀ ((w231176 h hG).eqv.v062926 u₀), ← split]
    refine (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (w142192 h hG O 1 0)).2.2.symm.trans ?_
    have w224517 := O.Z.w224517 hψ (w823771 0) (d := w135277 (v663444 0 : w617383 p j)) (by simp [w688438])
    change w530770 (O.w779923 Φ) (O.G' (v663444 0)) = _
    rw [hΦ.w779923, w549718, w044525, w903466.w478944.w828581 w224517
        (w304307 hψ (O.Z.w338977.cone.smul _ _
            (w102173 O h hG (w140190 0) (w140190 1)))
          (by simp [w688438])) (w304307 hψ w403448 (by simp [w688438])),
              (w403448.w740982 hψ).1 _ (w140190 0),
      w659468, w661912, w319931, w864227, w170332 h hG u₀,
      show w530770 (O.G' (v663444 0)) (O.G' (v663444 1)) = _ from
          (w526243 h hG O.T (w142192 h hG O 1 0) (w142192 h hG O 1 1)).2.2]
    simp [show w530770 (G.up (j + 1) (w864189 (v099498 1 0))) (G.up (j + 1) (w864189 (v099498 1 1))) =
        0 from w823635 h hG g₀.w405995]
  have le : Le q fun E => w452652 η' l' • w851296 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, w188269, i₂⟩ := w250976.1 (w000708 (p := p) (j := j))
    have plus : w406324 (v395425 p l' • w851296 W (w694725 p j 2) ⊞₂ u) :=
        v050344.w982659 (Z := v908891 (w835325 p j 0 1) (w694725 p j 2))
      ((w140289 _).1.box _ (((w140289 _).1.smul _ _ (w866599 w188269.1)).mono (w240671 _ _)) _
        (hu.fix.mono (w918754 _ _))) w000708.1
    have e := w918049 τ plus (v384309 η' l')
    rw [fixed, w051627 w188269 i₂.symm hu.fix (w673578 h' ▸ le_add_self), w673578 h',
        add_tsub_cancel_right,
      hΦ.cut (hΦ.v062926 h hG), split, ← w736511, w497732, w497732, smul_comm, smul_comm τ, w700113 τ w188269.1,
          eqv τ _ u₀,
      (w231176 h hG).eqv τ _ u₁, t₀, t₁, t₂, w661912, w661912 (_ • w851296 W _)] at e
    have u₃ : w369767 (v908891 (v908891 (w694725 p j 1) fun ω => w694725 p j 0 ω + w694725 p j 2 ω) (w694725 p j 2)) :=
      w879404 w000708 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
          (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have w145165 := (w250976.1 (w250976.1 u₃).1).2.1
    have sh := w185264 w043592.eqv ((hG.w649889 h j.le_succ).2.2.1.smul (w452652 η' l')) u₃
        (w228972.w252960 _ w145165) (eqv.v062926 w145165)
    obtain ⟨-, w494783, i₁⟩ := w250976.1 (w173688 (w000708 (p := p) (j := j)))
    have w461042 : v050344 (w835325 p j 0 2) (w452652 η' l' • w851296 W (w694725 p j 2)) :=
      ((w140289 _).1.smul _ _ (w866599 w188269.1)).mono (w240671 _ _)
    have w733864 : v050344 (w835325 p j 0 2) (q (w694725 p j 0)) := (eqv.v062926 u₀).mono (w918754 _ _)
    have w463947 : v050344 (w835325 p j 0 2) (q fun ω => w694725 p j 0 ω + w694725 p j 2 ω) :=
      (eqv.v062926 w145165).mono (w733382 (w835325 p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
        w408906 i₁ (y := y) (y' := y') (w043592.w252960 _ u₁) (w043592.eqv.v062926 u₁) hy hy'
    have base : (q fun ω => w694725 p j 0 ω + w694725 p j 2 ω) ⊞₂ w452652 η' l' • w851296 W (w694725 p j 2) =
        q (w694725 p j 0) ⊞₂ w452652 η' l' • w851296 W (w694725 p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((w140289 _).1.box _ w463947 _ w461042)
          ((w140289 _).1.box _ w733864 _ w461042)).1,
        (cancel w463947 w461042).2, (cancel w733864 w461042).2, ← e, dist_eq_zero, w661912 _ (q _), w661912 _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := w080701.w352282.w855205 w494783 hE
    obtain rfl : w205776 g (w694725 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : w205776 g (w694725 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [w497732] at this
    rwa [eqv g _ w145165, eqv g _ u₀, smul_comm, w700113 g w188269.1] at this
  refine ⟨hψ, w228972, le, w117510, ?_, fun L hL => ?_⟩
  · have w246276 : q₀ ∈ w996485 G 1 := w736511 ▸ w669379 (w800500 h hG 1 0 eqv le w117510)
    have mG := (w536074 h hG (1 : w234091 p j)).1.smul (w452652 η' l') _ (w142192 h hG O 1 1)
    have e : O.w779923 Φ = w452652 η' l' • O.G' (v663444 1) ⊞₂ O.w779923 q₀ := by
      rw [← O.T.w827884, split]
      exact (w526243 h hG O.T mG w246276).2.1
    obtain ⟨w224517, w990904⟩ := O.w258524 h hG 1 1
    have off : ∀ {y : W.M.F}, v050344 (w694725 p j 0) y → (w636091 w509575 (1 : w234091 p j) 1).w932892 W y := fun hy => by
      rw [w636091, map_one]
      exact w673262.2 (((w288083 0).w658189 hy).v187697 (by simp [w325307]))
    have par := fun {y} hy => (w047611 (x := y) w224517 hy).v391426 (w452652 η' l')
    have k₀ := (w543049 w224517).smul (w452652 η' l') _ (w990904 _ (off ((w231176 h hG).eqv.v062926 u₀))).1
    have k₁ := (O.w977092 h hG hψ 1 1 (w140190 (j := j) 0)).1
    have w130028 := fun a => O.Z.w338977.cone.smul (w452652 η' l') _ (O.w223809 h hG (w140190 a))
    rw [hΦ.w779923, w549718, w658576, ← w354719 hψ (w130028 0) (w130028 1) (w140190 0),
        w661912 _ (O.w779923 q₀)] at e
    rw [w736511, ← w688438 (j := j), ← dist_eq_zero, ← w903466.w478944.w933315 (w586972 w224517 (w452652 η' l'))
      (par (w990904 _ (off f₀)).1) (par ((w543049 w224517).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := w080701.w352282.w855205 u₀ hL
    have p₁ := w309439 (D := D) (j := j + 1)
        (w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') hψ)
    have p₂ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w485894.const (p := p) 0)
    rw [← eqv g _ u₀, ← w077661 _ g _ u₀, v201174, ← p₁.eqv g _ u₀, w736511]
    refine w549104 g (le_antisymm (le_trans (w036308 fun t => ?_) hΦ.w305471.le) (w794165 _ _ _))
    have hp : 3 ≤ p := by linarith [h.w868376]
    have x₀ := (w140289 _).1.smul t _ (w599591 (W := W) u₀).2
    have x₁ := (w140289 _).1.smul t _ (w599591 (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, w521195 x → v050344 (w694725 p j 1) x → w521195 (x ⊞₂ t • w532075 W (j + 1) (w694725 p j 1)) →
        v050344 (w694725 p j 0) y →
        w831599 (w694725 p j 0) ((x ⊞₂ y) ⊞₂ t • w106172 W j) = y ⊞₂ t • w532075 W (j + 1) (w694725 p j 0) :=
                fun w733626 fx w871309 w971534 => by
      have w197121 := (w140289 _).1.box _ w971534 _ x₀
      rw [w106172, w661912 (w532075 W _ _), w658576,
        (w986775 ind.symm w733626 ((w599591 u₁).1.smul t) w871309 fx x₁ w971534 x₀).2.2,
        w106827 ind.symm (fun _ _ e => e) w871309 ((w140289 _).1.box _ fx _ x₁) w197121, w831599,
        w999090 ((w140289 _).1.w014900 (w140289 _).2) w197121]
    have w570789 := ((O.w823148 h hG).smul h hG (w452652 η' l')).w305471 _ u₁
    rw [← pr (w043592.w252960 _ u₁) (w043592.eqv.v062926 u₁)
        ((w570789.w117678 u₁ hp (w935758 ((w485894.const 0).smul _))).1 t) f₀,
      ← pr ((w309439 p₂).w252960 _ u₁) ((w309439 (D := D) p₂).eqv.v062926 u₁)
        (((w269777 _ _).w117678 u₁ hp p₂).1 t) (p₁.eqv.v062926 u₀), ← split,
            w661912 (w901719 D _ _ (w694725 p j 1))]
    exact ((w576907 ((w140289 (w694725 p j 0)).1.w014900 (w140289 _).2)).dist_le_mul _ _).trans_eq
        (one_mul _)

end w439130.E.w999802.v468098
