module
public import P.M19925

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w264836
open w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone.w954366

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem w651082 (g : w328301) (y : W.M.F) :
    g • y = w322504.w842033 (W.act.hom g) (fun A => W.w610832 g Unit A) y := by
  show W.v481252 g y = _
  apply w560912.ext
  funext a
  rw [w322504.w829031, w058570.w372066]

omit [W.IsDense] in
private theorem w248499 (g : w328301) (N' : Finset (OnePoint (w702044 p))) (z : OnePoint (w702044 p) → W.M.F)
    (s : OnePoint (w702044 p)) : g • w926984 p N' z s = w926984 p N' (fun v => g • z v) s := by
  simp only [w651082]
  rw [w761758]

omit [W.IsDense] in
private theorem w019253 (g : w328301) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.w648701 g x y

omit [W.IsDense] in
private theorem w530288 (g : w328301) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.w527087 g c x

omit [W.IsDense] in
private theorem w469737 (hn : 1 ≤ n) (hE : w369767 (v908891 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') : w999350 E₁ E₂ w (w339665 E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := w369767.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := w369767.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, w117678 p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [w790421, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, w117678 p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have w110546 : w117678 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [w790421, map_one]
  have w579870 : w117678 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [w790421, map_zero]
  refine ⟨Matrix.of ![w339665 (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [w791363, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [v957874, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), w117678 p 0 (x - y) = w117678 p 0 x - w117678 p 0 y := by
      intro x y
      simp only [w790421, map_sub]
    rw [hsub, w197875, w197875, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [w339665, a₁, b₁, w110546, w579870]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [w339665, b₁, b₂, w110546, w579870, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [w339665, a₁, b₁, a₂, b₂, w110546, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [v957874, w339665, Fin.sum_univ_two]
    | coe s' => simp [v957874, w339665, Fin.sum_univ_two]

private theorem w253396 (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) (he : w849085 n e)
    (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (w560495 : ∀ μ ∈ v383305 p, b 0 μ ≤ ϱ)
    (hE : w369767 (v908891 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : w131897 → ZMod (p ^ n)}
    (hF : w999350 E₁ E₂ v L L') {M : ℕ} {Z : w131897 → Fin M → ZMod (p ^ n)} (hT : w369767 (v908891 (v908891 E₁ E₂) Z))
    (σ : w328301) (w519287 : w205776 σ L = L) (w504167 : w205776 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (w938694 : w205776 σ (w339665 E₁ E₂ w) = fun ω => w339665 E₁ E₂ w ω + κ (Z ω)) :
    σ • (w372404 S n b e E₁ E₂ w ⊞₂ ϱ • w851296 W Z) = w372404 S n b e E₁ E₂ w ⊞₂ ϱ • w851296 W Z := by
  have w168374 := w469737 hn hE hvw hF
  have w430777 : w369767 (v908891 (w339665 E₁ E₂ w) L) := w999350.w291054 hE w168374
  have hX : w369767 (w339665 E₁ E₂ w) := w430777.v206528
  have hL : w369767 L := w430777.snd
  have w512847 : w369767 Z := hT.snd
  have w478534 : Indep (v908891 E₁ E₂) Z := hT.v255836
  have hfX := (w493426 w168374).1
  have w524057 := (w493426 w168374).2
  have w803274 : Indep Z (v908891 L (w339665 E₁ E₂ w)) :=
    w478534.symm.mono (w063112.w656511 Z) fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨w524057 ω ω' (by simp [v908891, h.1, h.2]), hfX ω ω' (by simp [v908891, h.1, h.2])⟩
  have w367846 : Indep L (v908891 Z (w339665 E₁ E₂ w)) := (w803274.v084743 w430777.v255836.symm).2
  have hXZ : Indep (w339665 E₁ E₂ w) Z := w478534.mono hfX (w063112.w656511 Z)
  have hX' : w369767 (fun ω => w339665 E₁ E₂ w ω + κ (Z ω)) :=
    (w369767.w153800 (w250976.2 ⟨hX, w512847, hXZ⟩) κ).v206528
  have w626607 : v050344 (v908891 Z (w339665 E₁ E₂ w)) (ϱ • w851296 W Z) :=
    (w558959 ϱ w512847).mono (w063112.w918754 Z _)
  have w070539 : v050344 (v908891 Z (w339665 E₁ E₂ w)) (w255659 S n b (w339665 E₁ E₂ w)) :=
    ((w005909 S hb).eqv.v062926 hX).mono (w063112.w240671 _ _)
  have w145555 : v050344 (v908891 Z (w339665 E₁ E₂ w)) (w255659 S n b fun ω => w339665 E₁ E₂ w ω + κ (Z ω)) :=
    ((w005909 S hb).eqv.v062926 hX').mono fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : w521195 (w255659 S n e L) := (w005909 S he).w252960 L hL
  have w909329 : v050344 L (w255659 S n e L) := (w005909 S he).eqv.v062926 hL
  rw [w685585 S hb he hint hE w168374, w019253, w019253, w530288,
    (w005909 S hb).eqv σ _ hX, w938694, (w005909 S he).eqv σ L hL, w519287, w401404 σ Z w512847, w504167,
    w661912 (w255659 S n b _) (w255659 S n e L), ← (w408906 w367846 hN w909329 w145555 w626607).2,
    w465249 S κ hb w560495 hX hXZ, (w408906 w367846 hN w909329 w070539 w626607).2, w661912 (w255659 S n e L)]

private theorem w354766 {b e : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) (he : w849085 n e)
    (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (w766340 : ∀ μ ∈ v383305 p, e 0 μ ≤ ϱ)
    (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)}
    (hF : w999350 E₁ E₂ v L L') {M : ℕ} {Z : w131897 → Fin M → ZMod (p ^ n)} (hT : w369767 (v908891 (v908891 E₁ E₂) Z))
    (σ : w328301) (w519287 : w205776 σ L = L) (w504167 : w205776 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (w943716 : w205776 σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (w372404 S n b e E₁ E₂ v ⊞₂ ϱ • w851296 W Z) = w372404 S n b e E₁ E₂ v ⊞₂ ϱ • w851296 W Z := by
  have w257914 : w369767 (v908891 L L') := w999350.w291054 hE hF
  have hL : w369767 L := w257914.v206528
  have hL' : w369767 L' := w257914.snd
  have w512847 : w369767 Z := hT.snd
  have w478534 : Indep (v908891 E₁ E₂) Z := hT.v255836
  have w524057 := (w493426 hF).1
  have w226572 := (w493426 hF).2
  have w769154 : Indep Z (v908891 L L') :=
    w478534.symm.mono (w063112.w656511 Z) fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨w524057 ω ω' (by simp [v908891, h.1, h.2]), w226572 ω ω' (by simp [v908891, h.1, h.2])⟩
  have w528171 : Indep L (v908891 Z L') := (w769154.v084743 w257914.v255836).2
  have w079372 : Indep L' Z := w478534.mono w226572 (w063112.w656511 Z)
  have hY' : w369767 (fun ω => L' ω + κ (Z ω)) := (w369767.w153800 (w250976.2 ⟨hL', w512847, w079372⟩) κ).v206528
  have w626607 : v050344 (v908891 Z L') (ϱ • w851296 W Z) := (w558959 ϱ w512847).mono (w063112.w918754 Z _)
  have w722417 : v050344 (v908891 Z L') (w255659 S n e L') := ((w005909 S he).eqv.v062926 hL').mono (w063112.w240671 _ _)
  have w572763 : v050344 (v908891 Z L') (w255659 S n e fun ω => L' ω + κ (Z ω)) :=
    ((w005909 S he).eqv.v062926 hY').mono fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : w521195 (w255659 S n b L) := (w005909 S hb).w252960 L hL
  have w909329 : v050344 L (w255659 S n b L) := (w005909 S hb).eqv.v062926 hL
  rw [w685585 S hb he hint hE hF, w019253, w019253, w530288,
    (w005909 S hb).eqv σ L hL, w519287, (w005909 S he).eqv σ L' hL', w943716, w401404 σ Z w512847, w504167,
    ← (w408906 w528171 hN w909329 w572763 w626607).2, w465249 S κ he w766340 hL' w079372, (w408906 w528171 hN w909329 w722417 w626607).2]

theorem w888772 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ}
    (hlo : 0 < lo) (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset v642603} {M : ℕ} (hM : 1 ≤ M) {Z : w131897 → Fin M → ZMod (p ^ n)} (w336062 : w369767 Z)
    (w781847 : (w036615.v114596 J).Is Z) (hI : DependsOn (v908891 E₁ E₂) (I : Set v642603)) (hIJ : Disjoint I J) :
    w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L ⊞₂
        θ • w255659 S n (w352953 U m (N.card : ℝ≥0)⁻¹) L') (w817971 S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * w530770 (w851296 W L') (θ • w255659 S n (w352953 U m (N.card : ℝ≥0)⁻¹) L') -
      w225675 (θ • w255659 S n (w352953 U m (N.card : ℝ≥0)⁻¹) L') *
        dist (w817971 S n N U m E₁ E₂ hi.toNNReal Z) (w628217.w220534 _ (hi.toNNReal • w851296 W Z)) / √(M : ℝ) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L)
        (w817971 S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have w257914 : w369767 (v908891 L L') := w999350.w291054 hE hF
  have hL : w369767 L := w257914.v206528
  have hL' : w369767 L' := w257914.snd
  have w478534 : Indep (v908891 E₁ E₂) Z :=
    w188743 hI (w063112.w963161 w781847) hIJ
  have hT : w369767 (v908891 (v908891 E₁ E₂) Z) := w250976.2 ⟨hE, w336062, w478534⟩
  obtain ⟨g, hg, w977443, w698589, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have w986290 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have w670335 : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have w445729 : DependsOn (v908891 (v908891 E₁ E₂) Z) ((I ∪ J : Finset v642603) : Set v642603) := by
    have h1 := hI.mono (show ((I : Set v642603)) ⊆ ((I ∪ J : Finset v642603) : Set v642603) by simp)
    have h2 := (w063112.w963161 w781847).mono
      (show ((J : Set v642603)) ⊆ ((I ∪ J : Finset v642603) : Set v642603) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : w328301, w205776 σ (v908891 (v908891 E₁ E₂) Z) =
      v908891 (fun ω => v908891 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := w369767.w153800 hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have w071616 : DependsOn (v908891 (fun ω => v908891 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset v642603) : Set v642603) := by
      intro x y hxy
      have h := w445729 hxy
      simp only [v908891, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj w445729 w071616 (w063112.w664926 hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have w249129 : ∀ j, w205776 (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have w873795 : ∀ j, w205776 (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have w504167 : ∀ j, w205776 (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have w519287 : ∀ j, w205776 (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (w249129 j) ω
    have e2 := congrFun (w873795 j) ω
    simp only [w205776, Function.comp_apply] at e1 e2 ⊢
    rw [w977443]
    simp only [v957874, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * w986290
  have w943716 : ∀ j, w205776 (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (w249129 j) ω
    have e2 := congrFun (w873795 j) ω
    simp only [w205776, Function.comp_apply] at e1 e2 ⊢
    rw [w698589]
    simp only [v957874, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * w670335
  have w938694 : ∀ j w, w205776 (σ j) (w339665 E₁ E₂ w) = fun ω => w339665 E₁ E₂ w ω +
      w339665 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (w249129 j) ω
    have e2 := congrFun (w873795 j) ω
    simp only [w205776, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [w205776, w339665] using e2
    | coe s =>
      simp only [w205776, Function.comp_apply, w339665, e1, e2]
      ring
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ ∧
      w398937 (m + 1) (w868153 U) (i + 1) μ ≤ w398937 m (w868153 U) i μ := by
    intro i μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have w152636 : ∀ μ, w868153 U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (w930454 hμ).2
    · simp [w868153, Set.indicator_of_notMem hμ]
  have w055743 : ∀ μ ∈ v383305 p, w398937 (m + 1) (w868153 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [w398937, Nat.succ_pos m, ite_true]
    exact w152636 μ
  have he0 : ∀ μ ∈ v383305 p, w398937 m (w868153 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [w398937]
    split_ifs
    · exact w152636 μ
    · exact zero_le
  have w079547 : ∀ j s', σ j • (w817971 S n N U m E₁ E₂ hi.toNNReal Z).v892529 s' =
      (w817971 S n N U m E₁ E₂ hi.toNNReal Z).v892529 s' := by
    intro j s'
    unfold w817971 w784561
    have w833458 : ∀ w : OnePoint (ZMod p), σ j • (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • w851296 W Z) = w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • w851296 W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact w354766 S hb he hint he0 hE hF hT (σ j) (w519287 j) (w504167 j) (fun z => z j) (w943716 j)
      · exact w253396 S hn hb he hint w055743 hE hwv hF hT (σ j) (w519287 j) (w504167 j)
          (fun z => w339665 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (w938694 j w)
    rw [w628217.w407761, w865830, w530288, w248499, w771558 p _ _ _ _ fun x _ => w833458 _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := w280586 hW hU hUI hm hε
  have w090687 := w703127 θ hpe
  have w400513 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := w908911 (n := n) w400513 h1b
  have hxt := w703127 t hx
  have w226572 := (w493426 hF).2
  have w524057 := (w493426 hF).1
  have w129252 : Indep L' Z := w478534.mono w226572 (w063112.w656511 Z)
  have hYW : w369767 (v908891 L' Z) := w250976.2 ⟨hL', w336062, w129252⟩
  have w769154 : Indep Z (v908891 L L') :=
    w478534.symm.mono (w063112.w656511 Z) fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨w524057 ω ω' (by simp [v908891, h.1, h.2]), w226572 ω ω' (by simp [v908891, h.1, h.2])⟩
  have w467514 : Indep L (v908891 L' Z) :=
    ((w769154.v084743 w257914.v255836).2).mono (w063112.w656511 L) fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := w704368 (w817971 S n N U m E₁ E₂ hi.toNNReal Z) (v343061 (K := w702044 p) p v) hM hYW w467514
    ((w005909 S hxt).w252960 L hL) ((w005909 S hxt).eqv.v062926 hL) (w005909 S w090687) hi.toNNReal σ w519287 w943716 w079547
  rw [w524991 S hx t hL, w524991 S hpe θ hL'] at key
  exact key

end w883580.w264836
