module

public import P.M97387
public import P.M59638
public import P.M27767
public import P.M63302
public import P.M89077
public import P.M14894
public import P.M17602
public import P.M98724
public import P.M82141
public import P.M90821
public import P.M28692
public import P.M94274
public import P.M68071
public import P.M74183

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w073957 {u u' y : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (hk : w560912.w746031 u u' y) (hy : y.v463997 = 0) : w883580.w316019 S.v485645 u y = 0 := by
  have hu0 := v690086.w950391.w745794 hu
  have w343311 := v690086.w950391.w745794 hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' w339905 (S.v885041 y) (S.v485645.w453492 y y).2.1
  have w747348 := (S.v485645.w429547 (h.W.F x) y).1
  have w583709 := (S.v485645.w429547 (h.W.F x') y).1
  rw [w883580.w738729 hu0, w883580.w738729 hy] at w747348
  rw [w883580.w738729 w343311, w883580.w738729 hy] at w583709
  have w532320 := (w339905.w584887 y).1 hk
  rw [w044525 y, w044525 y] at w532320
  unfold w883580.w316019
  linarith

theorem w382473 {u u' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u') :
    w560912.w880964 (S.v040221 u) (S.v040221 u') := by
  exact w300501.w382473 S hu hu' w339905

theorem w965826 {u u' y : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (hk : w560912.w746031 u u' y) :
    w560912.w746031 (S.v040221 u) (S.v040221 u') (S.v040221 y) ∧ w530770 (S.v040221 y) (S.v040221 u) = w530770 y u ∧
      S.v040221 (y ⊞₂ u) = S.v040221 y ⊞₂ S.v040221 u := by
  exact w300501.w965826 S hu hu' w339905 hk

theorem w122012 (w760178 : w036615) (t : ℝ≥0) : w560912.w880964 (S.v040221 (t • w760178.top h.W)) (S.v040221 (t • w760178.v480196 h.W)) := by
  have hg : w663204 w760178.g.1 := w760178.g.2
  have hT : v690086.w950391 h (w760178.top h.W) := by
    rw [w036615.v385934 (W := h.W)]
    have hp := w437213 (w063112.w977788 w760178.I)
    exact ⟨(w142571.F (Setoid.ker (w886509 w760178.I))).move w760178.g.1, hp.move hg, (h.W.w692932 w760178.g hp).symm⟩
  exact w300501.w382473 S (v690086.w950391.smul hT t) (v690086.w950391.smul (v690086.w242078 w760178) t)
    ((w036615.w224517 (W := h.W) w760178).smul t)

theorem w100164 {κ : Type} (s : Finset κ) (g : w354531 v642603) (I : κ → Finset v642603)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    w560912.w880964 (S.v040221 (w381257 s fun i => t i • (w036615.mk g (I i)).top h.W))
      (S.v040221 (w381257 s fun i => t i • (w036615.mk g (I i)).v480196 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have w675870 : ∀ J : Finset v642603, (w142571.F (w253013 J)).v818032 := fun J => by
    have := w437213 (w063112.w977788 J)
    rwa [w787874] at this
  have hT : ∀ i ∈ s.toList, (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.F (w253013 (I i)))).v818032 ∧
      (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.F (w253013 (I i)))).w892331 (I i) := fun i _ =>
    w883580.Field.v690086.w993584.w334622.w129045.w517027 (t i) (w675870 (I i)) (w142571.w861120 le_rfl)
  have hN : ∀ i ∈ s.toList, (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.w747705 ⊤ (I i))).v818032 ∧
      (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.w747705 ⊤ (I i))).w892331 (I i) := fun i _ =>
    w883580.Field.v690086.w993584.w334622.w129045.w517027 (t i) (w497121 (I i)) (w142571.w566887 le_top)
  have w605006 := w883580.Field.v690086.w993584.w334622.w129045.w485253 h.W I s.toList _ hnd hdis hT
  have w114542 := w883580.Field.v690086.w993584.w334622.w129045.w485253 h.W I s.toList _ hnd hdis hN
  have eT : (w381257 s fun i => t i • (w036615.mk g (I i)).top h.W) =
      g • h.W.F (w142571.w849374 (s.toList.map fun i => w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.F (w253013 (I i))))) := by
    unfold w381257
    rw [show (fun i => t i • (w036615.mk g (I i)).top h.W) =
        fun i => g • h.W.F (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.F (w253013 (I i)))) from
        funext fun i => w883580.Field.v690086.w993584.w334622.w129045.v443867 h.W (t i) g (I i), w883580.Field.v690086.w993584.w334622.w129045.w215059, w605006.2.2]
  have w240417 : (w381257 s fun i => t i • (w036615.mk g (I i)).v480196 h.W) =
      g • h.W.F (w142571.w849374 (s.toList.map fun i => w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.w747705 ⊤ (I i)))) := by
    unfold w381257
    rw [show (fun i => t i • (w036615.mk g (I i)).v480196 h.W) =
        fun i => g • h.W.F (w883580.Field.v690086.w993584.w334622.w129045.w316726 (t i) (w142571.w747705 ⊤ (I i))) from
        funext fun i => w883580.Field.v690086.w993584.w334622.w129045.v557855 h.W (t i) g (I i), w883580.Field.v690086.w993584.w334622.w129045.w215059, w114542.2.2]
  have hg : w663204 g.1 := g.2
  have w485854 : v690086.w950391 h (w381257 s fun i => t i • (w036615.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, w605006.1.move hg, (h.W.w692932 g w605006.1).symm⟩
  have w069785 : v690086.w950391 h (w381257 s fun i => t i • (w036615.mk g (I i)).v480196 h.W) := by
    rw [w240417]
    exact ⟨_, w114542.1.move hg, (h.W.w692932 g w114542.1).symm⟩
  have hO : w560912.w880964 (w381257 s fun i => t i • (w036615.mk g (I i)).top h.W)
      (w381257 s fun i => t i • (w036615.mk g (I i)).v480196 h.W) := by
    rw [eT, w240417]
    unfold w560912.w880964
    simp only [w058570.v050755]
    rw [← w058570.w648701, w883580.Field.v690086.w993584.w334622.w129045.w869368 h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => w883580.Field.v690086.w993584.w334622.w129045.w945564 h.W (t i) (I i)), w058570.w396783]
  exact w300501.w382473 S w485854 w069785 hO

theorem w457694 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 (v908891 Z Z')) :
    S.w664428 (v908891 Z Z') = S.w664428 Z ⊞₂ S.w664428 Z' ∧ w530770 (S.w664428 Z) (S.w664428 Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := w250976.mp w512847
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨w608906, w772130⟩ := w878789 (W := h.W) hI
  obtain ⟨u', hu', w339905, -, w844260⟩ := w105722.w763920 (h := h) w512847 1
  rw [one_smul] at w339905 w844260
  have hy : w560912.w746031 (w851296 h.W Z) u' (w851296 h.W Z') :=
    w844260 _ (v690086.w950391.w252960 (v690086.w690848 hL')) (w866599 hL')
  obtain ⟨-, hip, w046396⟩ := w300501.w965826 S (v690086.w690848 hL) hu' w339905 hy
  refine ⟨?_, ?_⟩
  · show S.v040221 (w851296 h.W (v908891 Z Z')) = S.v040221 (w851296 h.W Z) ⊞₂ S.v040221 (w851296 h.W Z')
    rw [w608906, w661912, w046396, w661912]
  · show w530770 (S.v040221 (w851296 h.W Z)) (S.v040221 (w851296 h.W Z')) = 0
    rw [w044525, hip, w044525, w772130]

theorem w690573 {Γ Δ : Type} [Fintype Γ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 Z) (hZ' : w704569 Z' Z) :
    w530770 (S.w664428 Z) (S.w664428 Z') = H Z' := by
  have hL : Loc Z := w512847.1
  have hL' : Loc Z' := hL.w966344 hZ'
  have w766263 : v527728 (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : w369767 (v908891 Z fun _ => ()) := w369767.comp w512847 w766263
  obtain ⟨u', hu', w339905, w759933, -⟩ := w105722.w763920 (h := h) hP 1
  rw [one_smul] at w339905 w759933
  have hy : w560912.w746031 (w851296 h.W Z) u' (w851296 h.W Z') := w759933 _ ((w866599 hL').mono hZ')
  obtain ⟨-, hip, -⟩ := w300501.w965826 S (v690086.w690848 hL) hu' w339905 hy
  show w530770 (S.v040221 (w851296 h.W Z)) (S.v040221 (w851296 h.W Z')) = H Z'
  rw [w044525, hip, w044525, w040912 hL hZ']

theorem w102597 {u u' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (y : h.W.M.F) : w530770 (S.v040221 u) (S.v040221 y) ≤ -w530770 u' y := by
  exact w300501.w102597 S hu hu' w339905 y

theorem w345585 {u u' x y : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (hkx : w560912.w746031 u u' x) (w026327 : w560912.w746031 u u' y) (hx : x.v463997 = 0) (hy : y.v463997 = 0) :
    S.b y (S.v885041 (x ⊞₂ u)) = S.b y (S.v885041 x) + w530770 y u := by
  have hu0 := v690086.w950391.w745794 hu
  have w343311 := v690086.w950391.w745794 hu'
  have swap : ∀ {z : h.W.M.F}, w560912.w746031 u u' z → w560912.w746031 u' u z := fun hz a => by
    have := hz a
    unfold w560912.w911999 at this ⊢
    linarith
  have hd : w883580.w316019 S.v485645 u x = 0 := w073957 S hu hu' w339905 hkx hx
  have h1 := w883580.w639156 S.v485645 hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : w560912.w746031 u u' (x ⊞₂ u) := w339905.w867545 hkx w339905.w472739
  have hm : (x ⊞₂ u).v463997 = 0 := by rw [w560912.w115079, hx, hu0, add_zero]
  have hd' : w883580.w316019 S.v485645 u' (x ⊞₂ u) = 0 := w073957 S hu' hu w339905.symm (swap hk) hm
  have h2 := w883580.w639156 S.v485645 hy hm w343311
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, w339905.w527326 hkx] at h2
  have w145887 := (w339905.w584887 y).1 w026327
  linarith

theorem w617721 {u u' y : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (w026327 : w560912.w746031 u u' y) (hy : y.v463997 = 0) (n : S.X) (hn : S.w907786 n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := v690086.w950391.w745794 hu
  have hsy : ∀ r : ℝ≥0, (r • y).v463997 = 0 := fun r => by rw [w560912.w064075, hy, mul_zero]
  have w905690 : ∀ r : ℝ≥0, (r • u).v463997 = 0 := fun r => by rw [w560912.w064075, hu0, mul_zero]
  have w145887 := (w339905.w584887 y).1 w026327
  have w370123 : ∀ r : ℝ≥0, w560912.w746031 u u' (r • y) := fun r =>
    (w339905.w584887 _).2 (by rw [w126598, w126598, ← mul_add, w145887, mul_zero])
  have d1 : ∀ r : ℝ≥0, w883580.w316019 S.v485645 u (r • y) = 0 := fun r =>
    w073957 S hu hu' w339905 (w370123 r) (hsy r)
  have w537539 : ∀ (a : ℝ≥0) (w z : h.W.M.F), w883580.w316019 S.v485645 (a • w) z = a * w883580.w316019 S.v485645 w z := by
    intro a w z
    unfold w883580.w316019
    have e := S.v485645.w110835 a 0 w (S.v485645.v885041 z)
    rw [w560912.w352774] at e
    rw [e, w126598]
    ring
  have d2 : ∀ r : ℝ≥0, w883580.w316019 S.v485645 y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (w883580.w992500 S.v485645 hy (w905690 r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (w225675 y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (w225675 y ^ 2 + 1), hq.le⟩ with w090480
    have hr' : 0 < r' := hq
    have he : w883580.w316019 S.v485645 (r • u) (r' • y) ≤ 0 := by rw [w537539, d1, mul_zero]
    have w221939 := w607995 S.v485645 (w905690 r) hy hr' he
    have w347885 : (r' : ℝ) = ε / (w225675 y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * w225675 y ^ 2 / 2 ≤ ε := by
      rw [w347885, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w225675 y)]
    rw [zero_mul, zero_add] at w221939
    linarith
  show S.v485645.b y n + S.v485645.b u n ≤ S.v485645.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n v887503.o)
  have hq : 0 < dist n v887503.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n v887503.o ^ 2 / (2 * ε) + 1, hq.le⟩ with w709570
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n v887503.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := w337433 S.v485645 hy hu0 n hn ht
  simp only [w537539, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n v887503.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n v887503.o ^ 2 / (2 * ε) * (2 * ε) = dist n v887503.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem w455550 {u u' u'' α β β' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u')
    (hu'' : v690086.w950391 h u'') (w013774 : w560912.w880964 u u') (w946359 : w560912.w880964 u u'') (hα : w560912.w746031 u u' α)
    (hβ' : w560912.w746031 u u' β') (hβ : w560912.w746031 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    w530770 (S.v040221 α) (S.v040221 β) ≤ w530770 (S.v040221 α) (S.v040221 β') + w225675 α * o := by
  exact w976278.w455550 S hu hu' hu'' w013774 w946359 hα hβ' hβ hd

theorem w763920 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 (v908891 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, v690086.w950391 h u' ∧ w560912.w880964 (t • w851296 h.W Z) u' ∧
      (∀ y : h.W.M.F, v050344 Z y → w560912.w746031 (t • w851296 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, w521195 y → v050344 Z' y → w560912.w746031 (t • w851296 h.W Z) u' y := by
  exact w105722.w763920 w512847 t

end w920300.w379801
