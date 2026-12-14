module

public import P.M71240

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802.v468098
open w357961 w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}
variable [K : w652976]

variable [W.IsDense] {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem w977758.w252960 (hΦ : w977758 O η' l' u Φ) : w521195 Φ := by
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j 2
  have p₁ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w107884 (p := p) η' l')
  have p₂ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w485894.const (p := p) 0)
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  have w305471 : w623087 Ξ Φ (w964934 D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.w658189 (w297391 (w309439 p₁).eqv (w309439 p₂).eqv g₀.w405995))).trans hΦ.w305471
  simpa using w305471.w252960 R.w224517 ((w543049 R.w224517).box _ (R.w367966 D p₁ two_pos) _ (R.w367966 D p₂ one_lt_two))
    (w973160 (w309439 p₁) (w309439 p₂) g₀.w405995) R.inv 0

include h hG
theorem w977758.move (hΦ : w977758 O η' l' u Φ) (g : w234091 p j) : w687699 _ w509575 g • Φ ∈ w685684 G g {0, 1} (w452652 η' l') ∧
    O.w779923 (w687699 _ w509575 g • Φ) = w549718 O η' l' (v099498 g 0) (v099498 g 1) ∧ (w308885 g 0 1).w662836 (w687699 _ w509575 g • Φ) := by
  refine ⟨by simpa using w685684.move h hG hΦ.w144888 g, ?_, by simpa [w036615.w662836, w308885] using hΦ.on⟩
  rw [w787681.w779923, ← w482659, ← O.T.w250846, ← w787681.w779923, hΦ.w779923, w549718, w549718, ← w472086 h hG g (w140190 0),
    ← w472086 h hG g (w140190 1), ← O.w844495 h hG (w107884 η' l') g (w140190 0)]
  simp only [w696799.w392085, w322504.w127528, w322504.w919229]

theorem w591387 (i : ℕ) :
    w549718 O η' l' (v663444 0 + v663444 (2 * i + 2)) (v663444 1 + v663444 (2 * i + 3)) ⊞₂ w549718 O η' l' (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) =
      w549718 O η' l' (v663444 0) (v663444 1) ⊞₂ w549718 O η' l' (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) := by
  have hψ := w107884 (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have w403448 : ∀ {a b : w617383 p j}, w135277 a ≠ 0 → w135277 b ≠ 0 → O.Z.w543273 (w452652 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.w338977.cone.smul _ _ (w102173 O h hG ha hb)
  have ind := w618105 (w470425 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have w545244 : LinearIndependent (ZMod p) ![w135277 (v663444 0 : w617383 p j), w135277 (v663444 (2 * i + 2) : w617383 p j)] :=
    w618105 1 (by omega)
  have V := w323053 (O := O) h hG (w470425 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := w323053 (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.w649889 h j.le_succ).2.1
  have e := w629799 (w231176 h hG) (w231176 h hG) (w231176 h hG).eqv (w231176 h hG).eqv flat flat _ _
    ((w928487 zero_ne_one).v908891 (w928487 (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (w288986 (by omega))).w405995
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, w864189, w864189, w964112, w964112] at V
  rw [w549718, w549718, w549718, w271259 hψ (w403448 (b₀ ▸ w479567 _ 0) (b₁ ▸ w479567 _ 1))
      (w403448 (w140190 _) (w140190 _)) ind (i := 0) (by simp [w486378, w688438]) (by simp [w688438]),
    w271259 hψ (w403448 (w140190 _) (w140190 _)) (w403448 (w140190 _) (w140190 _)) w545244 (i := 0)
      (by simp [w688438]) (by simp [w688438]), w486378, O.Z.w357752 hψ w545244, ← w658576, ← w658576, V]
  exact congrArg₂ (fun x y => w452652 η' l' • x ⊞₂ y) ((congrArg O.w779923 e).trans V'.symm) rfl

theorem w977758.flat (hΦ : w977758 O η' l' u Φ) (i : ℕ) : w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ =
    Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := w299053 (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := w124516 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : v099498 (w229827 p j i * w987911 p j i) 0 = v663444 0 + v663444 (2 * i + 2) := by rw [w875652, c₀, ← a₀]
  have e₁ : v099498 (w229827 p j i * w987911 p j i) 1 = v663444 1 + v663444 (2 * i + 3) := by rw [w875652, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (w229827 p j i * w987911 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (w987911 p j i)
  have w821279 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := w685684.v657442 h hG (w493899 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := w685684.v657442 h hG (w493899 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have w825593 := w685684.v657442 h hG (w493899 (g' := 1) c₀ c₁) m₂
  have sp : w467740 (w470425 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = w467740 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => w094216 (1 : w234091 p j) hl
    have w124499 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => w094216 (w470425 p j i) hl
    refine w460078 ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one w124499 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at w124499
      exact ⟨⟨(Submodule.add_mem_iff_left _ w124499.2.1).1 w124499.1.1,
        (Submodule.add_mem_iff_left _ w124499.2.2).1 w124499.1.2⟩, w124499.2⟩
  rw [← dist_eq_zero, ← (w526243 h hG O.T (w685684.w314685 (w685684.v657442 h hG sp (w685684.box h hG w821279 m₃ m₄)))
      (w685684.w314685 (w685684.box h hG w821279 hΦ.w144888 w825593))).1, (w526243 h hG O.T (w685684.w314685 m₃) (w685684.w314685 m₄)).2.1,
    (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (w685684.w314685 w825593)).2.1, dist_eq_zero]
  change O.w779923 _ ⊞₂ O.w779923 _ = O.w779923 _ ⊞₂ O.w779923 _
  rw [g₁, g₂, hΦ.w779923, e₀, e₁, c₀, c₁, w591387 h hG]

theorem w977758.v062926 (hΦ : w977758 O η' l' u Φ) : v050344 (w835325 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, w278090⟩ := w084357 (p := p) (j := j) I
  replace w278090 := w278090 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := w299053 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := w124516 (p := p) (j := j) i
  have w494796 := w928487 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : w131897 → Γ}, w205776 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.w238273 hI w278090.symm w494796.v616128)
  have w511153 := w697222 (g := w987911 p j i) (by omega) c₂ c₃ c₄
  have cov' := w697222 (g := w229827 p j i * w987911 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [w875652, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [w875652, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [w875652, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := w348624 (w987911 p j i) zero_ne_one
  have is' := w348624 (w229827 p j i * w987911 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [w875652, w875652, c₀, c₁, ← v099498, ← v099498, a₀, a₁, w864189, w864189, w964112, w964112] at is'
  have on : w964890 (w112442 p j (2 * i + 2) (2 * i + 3)) (w687699 _ w509575 (w987911 p j i) • Φ) :=
    w078698.1 ((w036615.w381547 (is.symm.trans w494796.is) w511153 _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ = w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ :=
    w670696 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ w408325 hI w278090 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [w497732] at e
  rw [fixed, on γ I hI w278090, hΦ.flat h hG i] at e
  have off := hΦ.on.v187697 (W := W) (w288986 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (w890365 (hΦ.w252960.g _) (w078698.2 on) (w673262.2 (off.g hI w278090)) (w673262.2 off)).1,
    w661912, ← e, w661912, dist_self]

end w439130.E.w999802.v468098
