module

public import P.M01349

namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (w036308 w319931 w437832)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (w982659)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w051627 w918049 w622988 w999140 w106827 w621449)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ} {D : v873289 W} {G : w583508 W j}

theorem w855205 {Γ : Type} [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') :
    ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem w549104 (g : w328301) {Ξ x y : W.M.F} (h : w623087 Ξ x y) : w623087 (g • Ξ) (g • x) (g • y) := by
  unfold w623087 w831518 at h ⊢
  simpa only [← smul_comm g _ Ξ, ← w497732, _root_.dist_smul] using h
variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G) {u Φ : W.M.F}
include h hG
theorem w977758.v225764 (hΦ : w977758 O u Φ) : Φ ⊞₂ w452652 η l • G.up (j + 1) (w694725 p j 2) =
    w687699 _ w509575 (w598421 p j 1 2) • Φ ⊞₂ w452652 η l • G.up (j + 1) (w694725 p j 1) := by
  have ub := (w536074 h hG (1 : w234091 p j)).1
  have U : ∀ i, G.up (j + 1) (w694725 p j i) ∈ w996485 G 1 := w142192 h hG O 1
  have R := fun i => ub.smul (w452652 η l) _ (U i)
  have mv := hΦ.move h hG (w598421 p j 1 2)
  have s₀ : v099498 (w598421 p j 1 2) 0 = v663444 0 := w860378 1 2 0
  have s₁ : v099498 (w598421 p j 1 2) 1 = v663444 2 := w860378 1 2 1
  have sU := w685684.w314685 (w685684.v657442 h hG (w493899 (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (w231176 h hG).eqv.v062926 (w288083 i).w405995
  have c := fun {a b : W.M.F} (ha : v050344 (w835325 p j 1 2) a) (hb : v050344 (w835325 p j 1 2) b) =>
    (w408906 ((w288083 0).v255836 (w928487 (by norm_num)) (by simp [w112442, w325307]))
      ((w231176 h hG).w252960 _ (w288083 0).w405995) (F 0) ha hb).2
  refine dist_eq_zero.1 ((w526243 h hG O.T (ub.box _ (w685684.w314685 hΦ.w144888) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.w338977.cone.smul (w452652 η l) _
    (O.w223809 h hG (w140190 (j := j) a))
  have w806917 := fun a b => O.Z.w338977.cone.smul (w452652 η l) _
    (w102173 O h hG (w140190 (j := j) a) (w140190 (j := j) b))
  rw [(w526243 h hG O.T (w685684.w314685 hΦ.w144888) (R 2)).2.1, (w526243 h hG O.T sU (R 1)).2.1,
    w322504.w976979.w547964, w322504.w976979.w547964]
  change O.w779923 Φ ⊞₂ _ = O.w779923 (_ • Φ) ⊞₂ _
  rw [hΦ.w779923, mv.2.1, s₀, s₁, w549718, w549718, w354719 (w107884 η l) (w806917 0 1) (k 2) (w140190 0),
    w354719 (w107884 η l) (w806917 0 2) (k 1) (w140190 0), ← w658576, ← w658576]
  simp only [w787681.G', w787681.w779923]
  rw [← (w526243 h hG O.T (U 0) (U 1)).2.1, ← (w526243 h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (w526243 h hG O.T (U 0) (U 2)).2.1, ← (w526243 h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (w918754 _ _)) ((F 2).mono (w240671 _ _)), w661912 (G.up _ (w694725 p j 1)),
    c ((F 2).mono (w240671 _ _)) ((F 1).mono (w918754 _ _))]
theorem w977758.split (hΦ : w977758 O u Φ) : Φ = w452652 η l • G.up (j + 1) (w694725 p j 1) ⊞₂ w831599 (w694725 p j 0) Φ := by
  set g := w687699 _ w509575 (w598421 p j 1 2)
  have n := w238697 (w231176 h hG) (w452652 η l)
  have A := fun i => n.w252960 _ (w288083 i).w405995
  have B := fun i => n.eqv.v062926 (w288083 i).w405995
  have e₀ : w205776 g (w694725 p j 0) = w694725 p j 0 := by rw [w574996]; exact congrArg w864189 (w860378 1 2 0)
  have e₂ : w205776 g (w694725 p j 1) = w694725 p j 2 := by rw [w574996]; exact congrArg w864189 (w860378 1 2 1)
  have w427920 : v050344 (w835325 p j 0 2) (g • Φ) := by
    have := (hΦ.v062926 h hG).smul g
    rwa [show w205776 g (w835325 p j 0 1) = v908891 (w205776 g (w694725 p j 0)) (w205776 g (w694725 p j 1)) from rfl, e₀, e₂]
      at this
  have w596585 : v050344 (w835325 p j 1 0) Φ :=
    (hΦ.v062926 h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = w831599 (w835325 p j 1 0) (w452652 η l • G.up (j + 1) (w694725 p j 2) ⊞₂ Φ) := by
        rw [w106827 ((w288083 2).v255836 (w928487 one_ne_zero) (by simp [w112442, w325307]))
          (fun _ _ e => e)
          (A 2) (B 2) w596585, w831599, w999090 ((w140289 _).1.w014900 (w140289 _).2) w596585]
    _ = w831599 (w835325 p j 1 0) (w452652 η l • G.up (j + 1) (w694725 p j 1) ⊞₂ g • Φ) := by
        rw [w661912, hΦ.v225764 h hG, w661912]
    _ = _ := by
        rw [w680648 ((w288083 1).v255836 (w928487 (by norm_num)) (by simp [w112442, w325307]))
          (w918754 _ _) (A 1) (B 1) w427920, ← e₀, ← w622988, e₀,
          (show v050344 (w694725 p j 0) (w831599 (w694725 p j 0) Φ) from
            (w304560 (w140289 _).1 (w140289 _).2 Φ).1) g e₀]
theorem w977758.lift (hΦ : w977758 O u Φ) {a a' : ℝ → ℝ≥0} (hu : w569116 O (v395425 p l) a a' u) :
    O.Lift (w452652 η l) (v034202 η l) (w963006 (w694725 p j 0) (w831599 (w694725 p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := w831599 (w694725 p j 0) Φ
  have hψ := w107884 (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 (w928487 (p := p) (j := j) zero_ne_one).w405995
  have w971534 : v050344 (w694725 p j 0) y := (w304560 (w140289 _).1 (w140289 _).2 Φ).1
  obtain ⟨eqv, w736511⟩ := w621449 u₀ w971534
  set q := w963006 (w694725 p j 0) y
  have w043592 := w238697 (w231176 h hG) (w452652 η l)
  have a₁ := w043592.w252960 _ u₁
  have b₁ := w043592.eqv.v062926 u₁
  have w659517 := (w231176 h hG).eqv
  have cf := fun {Γ : Type} (Z : w131897 → Γ) => (w140289 (X := W.M.F) Z).1
  have ny : w521195 y := by
    rw [w999140, ← (w025576 ind.symm a₁ b₁ w971534).1, ← sp, ← w999140]
    exact hΦ.w252960
  have w228972 : w762319 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := w855205 u₀ hL
    rw [← eqv g _ u₀, w736511]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (w694725 p j i) ∈ w996485 G 1 := w142192 h hG O 1
  have w130028 := fun a => O.Z.w338977.cone.smul (w452652 η l) _
    (O.w223809 h hG (w140190 (j := j) a))
  have w117510 : ∀ L, w369767 L → w530770 (q L) (G.up (j + 1) L) = w452652 η l * (j * v489123 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := w855205 u₀ hL
    rw [← eqv g _ u₀, ← w659517 g _ u₀, w446982, w736511,
      ← w437832 ind.symm a₁ b₁ w971534 (w659517.v062926 u₀), ← sp,
      ← (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (U 0)).2.2]
    have w224517 := O.Z.w224517 hψ (w823771 0) (d := w135277 (v663444 0 : w617383 p j)) (by simp [w688438])
    have k := O.w223809 h hG (w140190 (p := p) (j := j) 0)
    change w530770 (O.w779923 Φ) (O.G' (v663444 0)) = _
    rw [hΦ.w779923, w549718, w044525, w903466.w478944.w828581 w224517 (w304307 hψ (O.Z.w338977.cone.smul _ _
        (w102173 O h hG (w140190 0) (w140190 1))) (by simp [w688438]))
        (w304307 hψ k (by simp [w688438])), (k.w740982 hψ).1 _ (w140190 0), w659468,
      w661912,
      w319931, w864227, w170332 h hG u₀,
      show w530770 (O.G' (v663444 0)) (O.G' (v663444 1)) = _ from (w526243 h hG O.T (U 0) (U 1)).2.2]
    simp [show w530770 (G.up (j + 1) (w694725 p j 0)) (G.up (j + 1) (w694725 p j 1)) = 0 from
      w823635 h hG (w928487 zero_ne_one).w405995]
  have le : Le q fun E => w452652 η l • w851296 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, w188269, i₂⟩ := w250976.1 (w000708 (p := p) (j := j))
    have pl : w406324 (v395425 p l • w851296 W (w694725 p j 2) ⊞₂ u) :=
      v050344.w982659 (Z := v908891 (w835325 p j 0 1) (w694725 p j 2)) ((cf _).box _
        (((cf _).smul _ _ (w866599 w188269.1)).mono (w240671 _ _)) _ (hu.fix.mono (w918754 _ _)))
      w000708.1
    have e := w918049 τ pl (v384309 η l)
    rw [fixed, w051627 w188269 i₂.symm hu.fix (w673578 h ▸ le_add_self), w673578 h,
      add_tsub_cancel_right, hΦ.cut (hΦ.v062926 h hG), sp, ← w736511, w497732, w497732, smul_comm, smul_comm τ,
      w700113 τ w188269.1, eqv τ _ u₀,
      w659517 τ _ u₁, t₀, t₁, t₂, w661912, w661912 (_ • w851296 W _)] at e
    have u₃ : w369767 (v908891 (v908891 (w694725 p j 1) fun ω => w694725 p j 0 ω + w694725 p j 2 ω) (w694725 p j 2)) :=
      w879404 w000708 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have w145165 := (w250976.1 (w250976.1 u₃).1).2.1
    obtain ⟨-, w494783, i₁⟩ := w250976.1 (w173688 (w000708 (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : v050344 (w835325 p j 0 2) a) (hb : v050344 (w835325 p j 0 2) b) =>
      w408906 i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (w452652 η l) _ (w866599 w188269.1)).mono (w240671 (w694725 p j 0) _)
    have f₀ := (eqv.v062926 u₀).mono (w918754 _ (w694725 p j 2))
    have f₁ := (eqv.v062926 w145165).mono (w733382 (w835325 p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => w694725 p j 0 ω + w694725 p j 2 ω) ⊞₂ w452652 η l • w851296 W (w694725 p j 2) =
        q (w694725 p j 0) ⊞₂ w452652 η l • w851296 W (w694725 p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, w661912 _ (q _), w661912 _ (q _)]
      exact (w185264 w043592.eqv ((hG.w649889 h j.le_succ).2.2.1.smul (w452652 η l)) u₃ (w228972.w252960 _ w145165)
        (eqv.v062926 w145165)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := w855205 w494783 hE
    obtain rfl : w205776 g (w694725 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : w205776 g (w694725 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [w497732] at this
    rwa [eqv g _ w145165, eqv g _ u₀, smul_comm, w700113 g w188269.1] at this
  refine ⟨hψ, w228972, le, w117510, ?_, fun L hL => ?_⟩
  · have e : O.w779923 Φ = w452652 η l • O.G' (v663444 1) ⊞₂ O.w779923 y := by
      rw [← O.T.w827884, sp]
      exact (w526243 h hG O.T ((w536074 h hG 1).1.smul _ _ (U 1))
        (w736511 ▸ w669379 (w800500 h hG 1 0 eqv le w117510))).2.1
    obtain ⟨w224517, w990904⟩ := O.w258524 h hG 1 1
    have off : ∀ {x : W.M.F}, v050344 (w694725 p j 0) x → (w636091 w509575 (1 : w234091 p j) 1).w932892 W x := fun hx => by
      rw [w636091, map_one]
      exact w673262.2 (((w288083 0).w658189 hx).v187697 (by simp [w325307]))
    have par := fun {x} hx => (w047611 (x := x) w224517 hx).v391426 (w452652 η l)
    rw [hΦ.w779923, w549718, w658576, ← w354719 hψ (w130028 0) (w130028 1) (w140190 0), w661912 _ (O.w779923 y)] at e
    rw [w736511, ← w688438 (j := j), ← dist_eq_zero, ← w903466.w478944.w933315 (w586972 w224517 (w452652 η l))
      (par (w990904 _ (off w971534)).1) (par ((w543049 w224517).box _
        ((w543049 w224517).smul _ _ (w990904 _ (off (w659517.v062926 u₀))).1) _
        (O.w977092 h hG hψ 1 1 (w140190 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := w855205 u₀ hL
    have p₁ := w309439 (D := D) (j := j + 1)
      (w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η l) hψ)
    have p₂ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η l) (w485894.const (p := p) 0)
    rw [← eqv g _ u₀, ← w077661 _ g _ u₀, v201174, ← p₁.eqv g _ u₀, w736511]
    refine w549104 g (le_antisymm (le_trans (w036308 fun t => ?_) hΦ.w305471.le) (w794165 _ _ _))
    have hp : 3 ≤ p := by linarith [h.w868376]
    have x₀ := (cf _).smul t _ (w599591 (W := W) u₀).2
    have x₁ := (cf _).smul t _ (w599591 (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, w521195 a → v050344 (w694725 p j 1) a → w521195 (a ⊞₂ t • w532075 W (j + 1) (w694725 p j 1)) →
        v050344 (w694725 p j 0) b →
          w831599 (w694725 p j 0) ((a ⊞₂ b) ⊞₂ t • w106172 W j) = b ⊞₂ t • w532075 W (j + 1) (w694725 p j 0) :=
      fun w173738 fa na' fb => by
        have w551588 := (cf _).box _ fb _ x₀
        rw [w106172, w661912 (w532075 W _ _), w658576,
          (w986775 ind.symm w173738 ((w599591 u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          w106827 ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) w551588, w831599,
          w999090 ((cf _).w014900 (w140289 _).2) w551588]
    rw [← pr a₁ b₁ (((((O.w823148 h hG).smul h hG (w452652 η l)).w305471 _ u₁).w117678 u₁ hp
        (w935758 ((w485894.const 0).smul _))).1 t) w971534,
      ← pr ((w309439 p₂).w252960 _ u₁) ((w309439 (D := D) p₂).eqv.v062926 u₁)
        (((w269777 _ _).w117678 u₁ hp p₂).1 t) (p₁.eqv.v062926 u₀), ← sp,
      w661912 (w901719 D _ _ (w694725 p j 1))]
    exact ((w576907 ((cf _).w014900 (w140289 _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end w357961.w534253.w357961.w080701.w352282
