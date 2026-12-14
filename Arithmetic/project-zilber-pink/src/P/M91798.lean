module
public import P.M61405
public import P.M52367
public import P.M45846
public import P.M91076
public import P.M74850
public import P.M39319
public import P.M81204
public import P.M36440
public import P.M49111
public import P.M72875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w140910
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} {n : ℕ}

theorem w670983 (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w957514.w464998 t lam e w508236 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ v383305 p) :
    Cone.w550634 (w957514.w536034 t lam e om n) (w957514.v799669 t lam e om n) i μ =
      (w957514.w072119 t lam e om n + (1 / 2 : ℝ≥0) • Cone.w398937 (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := w957514.w221917 h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.w917391
    have h2 : 0 < 1 / (2 * e) := by have := h.w126749; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := w957514.w720946 h hμ0 0
    simp only [Cone.w550634, Pi.add_apply, Pi.smul_apply, Cone.w398937, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [w579144.w436240]
  · obtain ⟨-, -, h3, h4⟩ := w957514.w720946 h hμ0 (m + 1)
    obtain ⟨-, -, w977972, -⟩ := w957514.w720946 h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.w550634, Pi.add_apply, Pi.smul_apply, Cone.w398937, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (w977972 hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [w579144.w436240, w579144.v463997]
    · have hm : m < n := by omega
      have hx := w579144.w522108 hy
      have hu : w957514.w072119 t lam e om n (m + 1) μ = 0 := by
        simp [w957514.w072119, w957514.v512875, hμ0, heq]
      simp only [Cone.w550634, Pi.add_apply, Pi.smul_apply, Cone.w398937, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (w977972 hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : w579144.w436240 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [w579144.w436240, w579144.v463997] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : w957514.w536034 t lam e om n (m + 1) μ = 0 := by
        simp [w957514.w536034, w957514.v512875, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : w957514.w072119 t lam e om n (m + 1) μ = 0 := by
        simp [w957514.w072119, w957514.v512875, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.w550634, Cone.w398937, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem w470135 (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w957514.w464998 t lam e w508236 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ v383305 p) :
    Cone.w694829 (w957514.w536034 t lam e om n) (w957514.v799669 t lam e om n) i μ =
      (w957514.w561584 t lam e om n + (1 / 2 : ℝ≥0) • Cone.w398937 n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | w112245
  · obtain ⟨-, -, h3, -⟩ := w957514.w720946 h hμ0 i
    obtain ⟨-, -, -, h4⟩ := w957514.w720946 h hμ0 (i + 1)
    simp only [Cone.w694829, Pi.add_apply, Pi.smul_apply, Cone.w398937, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [w579144.w467756, w579144.v463997]
  · have ha : w957514.w536034 t lam e om n (i + 1) μ = 0 := by
      simp [w957514.w536034, w957514.v512875, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : w957514.v799669 t lam e om n i μ = 0 := by
      simp [w957514.v799669, w957514.v512875, hμ0, show ¬ i < n by omega]
    have hu : w957514.w561584 t lam e om n i μ = 0 := by
      simp [w957514.w561584, w957514.v512875, hμ0, show ¬ i < n by omega]
    simp [Cone.w694829, Cone.w398937, ha, hc, hu, show ¬ i < n by omega]

theorem w382646 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) : w849085 (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem w703127 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 m a) (t : ℝ≥0) : w849085 m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem w003311 {m j : ℕ} (hj : j ≤ m) : w849085 m (Cone.w398937 j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.w398937]; split_ifs <;> exact measurable_const
  · simp only [Cone.w398937]; split_ifs <;> simp
  · simp only [Cone.w398937]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.w398937, show ¬ i < j by omega]

theorem w024413 (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w957514.w464998 t lam e w508236 k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ v383305 p) :
    w957514.w561584 t lam e om n m μ ≤ w957514.w072119 t lam e om n m μ ∧
      w957514.w072119 t lam e om n (m + 1) μ ≤ w957514.w561584 t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := w957514.w221917 h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := w957514.w720946 h hμ0 m
    have hpi := w579144.w711526 hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, w977972, -⟩ := w957514.w720946 h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (w977972 hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : w957514.w072119 t lam e om n (m + 1) μ = 0 := by
          simp [w957514.w072119, w957514.v512875, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → w957514.w072119 t lam e om n j μ = 0 := fun j hj => by
      simp [w957514.w072119, w957514.v512875, hμ0, show ¬ j < n by omega]
    have w573381 : w957514.w561584 t lam e om n m μ = 0 := by
      simp [w957514.w561584, w957514.v512875, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), w573381]; exact ⟨le_rfl, le_rfl⟩

theorem w870911 [Fact p.Prime] {W : w630197 p} (x y : W.M.F) : v767560.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open w957514 in
theorem w482288 [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) (hW : w356041) {t lam e w508236 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om) {v : ℤ} {w651553 w479881 : w131897 → ZMod (p ^ n)}
    (w943045 : w369767 (v908891 w651553 w479881)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : w131897 → ZMod (p ^ (n + 1))}
    {R R' : w131897 → ρ} (hu : w369767 fun o => (E₁ o, E₂ o, R o, R' o))
    (w267359 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = w651553 o + (v : ZMod (p ^ n)) * w479881 o)
    (w106113 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = w479881 o) :
    v767560.mid ((w255659 S (n + 1) (w536034 t lam e om n) E₁ ⊞₂ w255659 S (n + 1) (v799669 t lam e om n) E₂) ⊞₂ w851296 W R)
        ((w255659 S (n + 1) (w536034 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          w255659 S (n + 1) (v799669 t lam e om n) E₂) ⊞₂ w851296 W R') =
      Cone.w372404 S n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • w851296 W (fun o => (E₁ o, w479881 o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := w431054 h
  have hn : n ≠ 0 := by
    have h1 := h.w917391
    have h2 : 0 < 1 / (2 * e) := by have := h.w126749; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have w265392 : w369767 (v908891 E₁ (v908891 E₂ (v908891 R R'))) := hu
  obtain ⟨w371426, w220781, hi1⟩ := w250976.1 w265392
  obtain ⟨w463963, w181890, w264240⟩ := w250976.1 w220781
  obtain ⟨hR, hR', w869122⟩ := w250976.1 w181890
  have w162810 : w369767 (v908891 (v908891 E₁ E₂) (v908891 R R')) := by
    have := w265392.comp (w546029 (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨w704217, -, w168095⟩ := w250976.1 w162810
  have hi12 : Indep E₁ E₂ := (w250976.1 w704217).2.2
  obtain ⟨w472964, w701097⟩ := w181844.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) w371426 hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : w369767 fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := w704217.comp (w546029 (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, w900957, hmem, hN, -⟩ := S.w500293 (E := ![E₁, E₂]) hF
  have w887846 : w704569 (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (v908891 E₁ E₂) := by
    intro ω ω' hω
    simp only [v908891, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have w188591 : ∀ x ∈ ℒ, w521195 x ∧ v050344 (v908891 E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono w887846⟩
  have m1 : ∀ s, w849085 (n + 1) s → w255659 S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.w616143 S hs)
  have w066881 : ∀ s, w849085 (n + 1) s → w255659 S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.w616143 S hs)
  have hf1 : w704569 E₁ (v908891 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : w704569 E₂ (v908891 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : w704569 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (v908891 E₁ E₂) :=
    fun ω ω' hω => by
      simp only [v908891, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : w704569 R (v908891 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have w687661 : w704569 R' (v908891 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := w382646 hc
  have hX1 := w382646 hX
  have w722820 := w382646 hY
  have hB1 : w849085 (n + 1) (Cone.w398937 (n + 1) 1) :=
    w003311 le_rfl
  have w347809 : w849085 (n + 1) (Cone.w398937 n 1) :=
    w003311 n.le_succ
  set a := w536034 t lam e om n with w112074
  set c := v799669 t lam e om n with w215133
  set w173406 : w131897 → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with w127106
  set A := w255659 S (n + 1) a E₁ with w880115
  set C := w255659 S (n + 1) c E₂ with w328731
  set A' := w255659 S (n + 1) a w173406 with w469233
  have w129223 := (S.w152097 w371426).2 _ (Cone.w616143 S (E := E₁) ha)
  have w153652 := (S.w152097 w463963).2 _ (Cone.w616143 S (E := E₂) hc1)
  have w281688 := (S.w152097 w472964).2 _ (Cone.w616143 S (E := w173406) ha)
  have w291635 := Cone.w372014 S ha hc w704217 1 1
  have w800729 : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = w173406 := by
    funext ω; simp [w127106]
  rw [w800729] at w291635
  set X := A ⊞₂ C with w591429
  set X' := A' ⊞₂ C with w866429
  have w239323 : w255659 S (n + 1) (Cone.w550634 a c) E₁ =
      w255659 S (n + 1) (w072119 t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • w255659 S (n + 1) (Cone.w398937 (n + 1) 1) E₁ := by
    rw [Cone.w530472 S (fun i μ hμ => w670983 hW h i μ hμ), Cone.w890105 S hX1 (w703127 hB1 _) w371426,
      Cone.w524991 S hB1 _ w371426]
  have w528673 : w255659 S (n + 1) (Cone.w694829 a c) E₂ =
      w255659 S (n + 1) (w561584 t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • w255659 S (n + 1) (Cone.w398937 n 1) E₂ := by
    rw [Cone.w530472 S (fun i μ hμ => w470135 hW h i μ hμ), Cone.w890105 S w722820 (w703127 w347809 _) w463963,
      Cone.w524991 S w347809 _ w463963]
  set w390683 := w255659 S (n + 1) (w072119 t lam e om n) E₁ with w812090
  set w207828 := w255659 S (n + 1) (w561584 t lam e om n) E₂ with w723097
  set B₁ := w255659 S (n + 1) (Cone.w398937 (n + 1) 1) E₁ with w518794
  set B₂ := w255659 S (n + 1) (Cone.w398937 n 1) E₂ with w829030
  have w179651 := m1 _ hX1
  have w077024 := w066881 _ w722820
  have w773977 := w900957.smul (1 / 2) _ (m1 _ hB1)
  have w229062 := w900957.smul (1 / 2) _ (w066881 _ w347809)
  have w645449 : (w390683 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (w207828 ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    w900957.box _ (w900957.box _ w179651 _ w773977) _ (w900957.box _ w077024 _ w229062)
  have w279777 : v050344 (v908891 R R') (w851296 W R) := (w866599 hR.1).mono hfR
  have w081719 : v050344 (v908891 R R') (w851296 W R') := (w866599 hR'.1).mono w687661
  have w012796 := fun {Γ : Type} (Z : w131897 → Γ) => (w140289 (X := W.M.F) Z).1
  have w974855 : w521195 X := (w025576 hi12 w129223.1 w129223.2 w153652.2).2 w153652.1
  have w328840 : w521195 X' := (w025576 w701097 w281688.1 w281688.2 w153652.2).2 w153652.1
  have w539497 : v050344 (v908891 E₁ E₂) X := (w012796 _).box _ (w129223.2.mono hf1) _ (w153652.2.mono hf2)
  have w917317 : v050344 (v908891 E₁ E₂) X' := (w012796 _).box _ (w281688.2.mono hfp) _ (w153652.2.mono hf2)
  have w789987 : w521195 (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • v767560.mid X X' := rfl
    rw [e2, w291635, w239323, w528673]
    exact (hN _ w645449).1.smul 2
  have w362322 := (w986775 w168095 w974855 w328840 w789987 w539497 w917317 w279777 w081719).2.2
  have hL : v767560.mid ((w255659 S (n + 1) (w536034 t lam e om n) E₁ ⊞₂ w255659 S (n + 1) (v799669 t lam e om n) E₂) ⊞₂ w851296 W R)
      ((w255659 S (n + 1) (w536034 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        w255659 S (n + 1) (v799669 t lam e om n) E₂) ⊞₂ w851296 W R') =
      ((w390683 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (w207828 ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • w851296 W R ⊞₂ (1 / 2 : ℝ≥0) • w851296 W R') := by
    show v767560.mid (X ⊞₂ w851296 W R) (X' ⊞₂ w851296 W R') = _
    rw [w870911, w362322, w658576, ← w870911, w291635, w239323, w528673, w658576]
  have w980278 : v040221 p n ∘ E₁ = fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o := funext w267359
  have w862623 : v040221 p n ∘ E₂ = w479881 := funext w106113
  have w658143 : v040221 p (n + 1) ∘ E₁ = E₁ := by funext o; simp [v040221]
  have w127438 : w255659 S n (w072119 t lam e om n) (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) = w390683 := by
    rw [← w980278, w812090, (Cone.w761562 S hX n.le_succ w371426).2]
  have w562764 : w255659 S n (w561584 t lam e om n) w479881 = w207828 := by
    rw [← w862623, w723097, (Cone.w761562 S hY n.le_succ w463963).2]
  have w769927 : w851296 W E₁ = B₁ := by rw [w518794, Cone.w206136 S hW le_rfl w371426, w658143]
  have w874364 : w851296 W w479881 = B₂ := by rw [w829030, Cone.w206136 S hW n.le_succ w463963, w862623]
  have hframe : Cone.w999350 w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) w479881 := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [v957874, Fin.sum_univ_two]
    · funext ω; simp [v957874, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [w117678, pow_zero, Nat.div_one]
      simp only [w339665, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have w706694 : Cone.w372404 S n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) =
      w390683 ⊞₂ w207828 := by
    rw [Cone.w685585 S hX hY (fun m μ hμ => w024413 hW h m μ hμ) w943045 hframe, w127438, w562764]
  have w072382 : w704569 (v908891 w479881 (v908891 R R')) (v908891 E₂ (v908891 R R')) := fun ω ω' hω => by
    simp only [v908891, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← w106113, ← w106113, hω.1]
  have w050955 : Indep E₁ (v908891 w479881 (v908891 R R')) := hi1.mono (fun ω ω' h => h) w072382
  have w288007 : Indep w479881 (v908891 R R') :=
    w264240.mono (fun ω ω' hω => by rw [← w106113, ← w106113, hω]) (fun ω ω' h => h)
  have w588374 : w851296 W (fun o => (E₁ o, w479881 o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (w851296 W R ⊞₂ w851296 W R')) := by
    rw [show (fun o => (E₁ o, w479881 o, R o, R' o)) = v908891 E₁ (v908891 w479881 (v908891 R R')) from rfl,
      (w878789 w050955).1, (w878789 w288007).1, (w878789 w869122).1, w769927, w874364]
  have w307738 : v050344 E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (w012796 _).smul _ _ ((S.w152097 w371426).2 _ (Cone.w616143 S (E := E₁) hB1)).2
  have w255587 : v050344 (v908891 E₂ (v908891 R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((w012796 _).smul _ _ ((S.w152097 w463963).2 _ (Cone.w616143 S (E := E₂) w347809)).2 : v050344 E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • w851296 W R ⊞₂ (1 / 2 : ℝ≥0) • w851296 W R' with w540422
  have w354973 : v050344 (v908891 R R') G := (w012796 _).box _ ((w012796 _).smul _ _ w279777) _ ((w012796 _).smul _ _ w081719)
  have w242832 : v050344 (v908891 E₂ (v908891 R R')) G := w354973.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have w870891 := (w408906 hi1 (hN _ w773977).1 w307738 w255587 w242832).2
  have w579273 : (1 / 2 : ℝ≥0) • w851296 W (fun o => (E₁ o, w479881 o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [w588374, w658576, w658576, w658576, w870891]
  have hcomm := w900957.w593003 w179651 w773977 w077024 w229062
  have mU : w390683 ⊞₂ w207828 ∈ ℒ := w900957.box _ w179651 _ w077024
  have w575652 : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := w900957.box _ w773977 _ w229062
  have hfin := (w986775 w168095 (w188591 _ mU).1 (w188591 _ w575652).1 (w188591 _ (w900957.box _ mU _ w575652)).1 (w188591 _ mU).2
    (w188591 _ w575652).2 (w012796 _).zero w354973).2.2
  rw [w360789, w305512] at hfin
  rw [hL, hcomm, w706694, w579273, hfin]


end w883580.w140910
