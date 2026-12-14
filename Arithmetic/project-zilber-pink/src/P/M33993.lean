module

public import P.M99884

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w346257
open _root_.w357961
open w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W}
  {G : w583508 W j}

variable [W.IsDense] {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem w977758.w252960 (hΦ : w977758 O η' l' u Φ) : w521195 Φ := by
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j 2
  have a := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w107884 (p := p) η' l')
  have b := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w485894.const (p := p) 0)
  have two := w928487 (p := p) (j := j) zero_ne_one
  have w305471 : w623087 Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.w658189 (w297391 (w309439 a).eqv (w309439 b).eqv two.w405995))).trans hΦ.w305471
  simpa using w305471.w252960 R.w224517 ((w543049 R.w224517).box _ (R.w367966 D a two_pos) _
    (R.w367966 D b one_lt_two)) (w973160 (w309439 a) (w309439 b) two.w405995) R.inv 0
private theorem w221433 (i : ℕ) : v099498 (w229827 p j i * w987911 p j i) 0 = v663444 0 + v663444 (2 * i + 2) ∧
    v099498 (w229827 p j i * w987911 p j i) 1 = v663444 1 + v663444 (2 * i + 3) := by
  rw [w875652, w875652, (w124516 i).1, (w124516 i).2.1]
  exact ⟨(w299053 i).1, (w299053 i).2.1⟩
include h hG
theorem w977758.move (hΦ : w977758 O η' l' u Φ) (g : w234091 p j) :
    w687699 _ w509575 g • Φ ∈ w685684 G g {0, 1} (w452652 η' l') ∧
    O.w779923 (w687699 _ w509575 g • Φ) = w549718 O η' l' (v099498 g 0) (v099498 g 1) ∧
      (w308885 g 0 1).w662836 (w687699 _ w509575 g • Φ) := by
  refine ⟨by simpa using w685684.move h hG hΦ.w144888 g, ?_, by simpa [w036615.w662836, w308885] using hΦ.on⟩
  rw [w787681.w779923, ← w482659, ← O.T.w250846, ← w787681.w779923, hΦ.w779923, w549718, w549718,
    ← w472086 h hG g (w140190 0), ← w472086 h hG g (w140190 1),
    ← O.w844495 h hG (w107884 η' l') g (w140190 0)]
  simp only [w696799.w392085, w322504.w127528, w322504.w919229]
theorem w591387 (i : ℕ) :
    w549718 O η' l' (v663444 0 + v663444 (2 * i + 2)) (v663444 1 + v663444 (2 * i + 3)) ⊞₂
            w549718 O η' l' (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) =
      w549718 O η' l' (v663444 0) (v663444 1) ⊞₂ w549718 O η' l' (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) := by
  have hψ := w107884 (p := p) η' l'
  have w403448 : ∀ {a b : w617383 p j}, w135277 a ≠ 0 → w135277 b ≠ 0 →
      O.Z.w543273 (w452652 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.w338977.cone.smul _ _ (w102173 O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![w135277 (v663444 0 : w617383 p j), w135277 (v663444 (2 * i + 2) : w617383 p j)] := w618105 1 (by omega)
  have w381272 := w618105 (w470425 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := w323053 (O := O) h hG (w470425 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at w381272
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), w864189, w864189, w964112,
    w964112] at sh
  rw [w549718, w549718, w549718, w271259 hψ (w403448 (b₀ ▸ w479567 _ 0) (b₁ ▸ w479567 _ 1))
      (w403448 (w140190 _) (w140190 _)) w381272 (i := 0) (by simp [w486378, w688438])
      (by simp [w688438]),
    w271259 hψ (w403448 (w140190 _) (w140190 _)) (w403448 (w140190 _) (w140190 _))
      base (i := 0) (by simp [w688438]) (by simp [w688438]), w486378, O.Z.w357752 hψ base,
    ← w658576, ← w658576, sh]
  have up := (hG.w649889 h j.le_succ).2.1
  have e := w629799 (w231176 h hG) (w231176 h hG) (w231176 h hG).eqv (w231176 h hG).eqv up up _ _
    ((w928487 zero_ne_one).v908891 (w928487 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (w288986 (by omega))).w405995
  congr 2
  exact (congrArg O.w779923 e).trans (w323053 h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem w977758.flat (hΦ : w977758 O η' l' u Φ) (i : ℕ) :
    w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ =
      Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := w124516 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := w221433 (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (w229827 p j i * w987911 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (w987911 p j i)
  have pB := w685684.v657442 h hG (w493899 (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have w523663 := w685684.v657442 h hG (w493899 (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := w685684.v657442 h hG (w493899 (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : w467740 (w470425 p j i) s = w467740 1 s := by
    refine w460078 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (w094216 1 z₀) (w094216 1 w₀)
    · rw [b₁]; exact add_mem (w094216 1 z₁) (w094216 1 w₁)
    · rw [B₂]; exact w094216 1 w₀
    · rw [B₃]; exact w094216 1 w₁
    · have m := sub_mem (w094216 (w470425 p j i) z₀) (w094216 _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (w094216 (w470425 p j i) z₁) (w094216 _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ w094216 (w470425 p j i) w₀ :)
    · exact (B₃ ▸ w094216 (w470425 p j i) w₁ :)
  have L := w685684.w314685 (w685684.v657442 h hG sp (w685684.box h hG (by simp) pB w523663))
  rw [← dist_eq_zero, ← (w526243 h hG O.T L (w685684.w314685 (w685684.box h hG (by simp) hΦ.w144888 n₁))).1,
    (w526243 h hG O.T (w685684.w314685 pB) (w685684.w314685 w523663)).2.1,
    (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (w685684.w314685 n₁)).2.1, dist_eq_zero]
  change O.w779923 _ ⊞₂ O.w779923 _ = O.w779923 _ ⊞₂ O.w779923 _
  rw [g₁, g₂, hΦ.w779923, f₀, f₁, c₀, c₁, w591387 h hG]
theorem w977758.v062926 (hΦ : w977758 O η' l' u Φ) : v050344 (w835325 p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, w965006⟩ := w084357 (p := p) (j := j) I
  have w278090 := w965006 i le_rfl
  obtain ⟨-, -, a₂⟩ := w299053 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := w124516 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := w221433 (p := p) (j := j) i
  have w327204 := w928487 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : w131897 → Γ}, w205776 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have w429742 := keep hγ
  have w535527 := keep (Renaming.w238273 hI w278090.symm w327204.v616128)
  have w883134 := w348624 (w987911 p j i) zero_ne_one
  rw [c₀, c₁] at w883134
  have w690391 : w964890 (w112442 p j (2 * i + 2) (2 * i + 3)) (w687699 _ w509575 (w987911 p j i) • Φ) :=
    w078698.1 ((w036615.w381547 (w883134.symm.trans w327204.is) (w697222 (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have w529680 := w348624 (w229827 p j i * w987911 p j i) zero_ne_one
  rw [f₀, f₁, w864189, w864189, w964112, w964112] at w529680
  have w066822 := w697222 (g := w229827 p j i * w987911 p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [w875652, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [w875652, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [w875652, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have w729448 := w670696 (hΦ.move h hG _).2.2 (fun ω => w529680 ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (w429742 ω)) (congrArg Prod.fst (w535527 ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (w429742 ω)) (congrArg Prod.snd (w535527 ω))))
    fun a b e => w066822 ▸ w408325 hI w278090 (w066822 ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [w497732] at e
  rw [w729448, w690391 γ I hI w278090, hΦ.flat h hG i] at e
  have off := hΦ.on.v187697 (W := W) (w288986 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (w890365 (hΦ.w252960.g _) (w078698.2 w690391) (w673262.2 (off.g hI w278090))
    (w673262.2 off)).1
  rw [w661912 _ (γ • Φ), w661912 _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end w357961.w534253.w357961.w560388.w346257
