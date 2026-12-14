module
public import P.M95462
public import P.M76756
public import P.M53961
public import P.M36440
public import P.M58996
public import P.M73033
public import P.M59085
public import P.M30296
public import P.M32731
public import P.M95172
public import P.M81169

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

theorem w221861 (x y : W.M.F) :
    w628217.w220534 (w143928.v254319 (w702044 p) p) (x ⊞₂ y) = w628217.w220534 (w143928.v254319 (w702044 p) p) x ⊞₂ w628217.w220534 (w143928.v254319 (w702044 p) p) y := by
  have hiso : Isometry (w628217.w220534 (w143928.v254319 (w702044 p) p) : W.M.F → w250134 p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := v758105 (w628217.w220534 (w143928.v254319 (w702044 p) p) a) (w628217.w220534 (w143928.v254319 (w702044 p) p) b)
    have h2 := v758105 a b
    rw [← w206583, ← w206583, w628217.w528445, w628217.w528445, w628217.w528445] at h1
    rw [← w206583, ← w206583] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact w191633 hiso.lipschitz (fun a z => w628217.w591086 z a) (hiso.dist_eq x y)

theorem w342624 (x y : W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y 0 0
  rw [w360789] at h
  exact h

theorem w615604 {R P ε₁ η θ δ M : ℝ} (w043364 : R ^ 2 = P) (w221876 : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (w527560 : η + ε₁ ≤ 1) (w965683 : 0 ≤ θ) (w663229 : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have w646646 : 0 ≤ M := by linarith
  have w316566 : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have w432643 : M ≤ M ^ 2 := by nlinarith
  have w456038 : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have w475049 : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have w303567 : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have w958800 : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ w965683
  have w950748 : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right w663229 hε0
  have w353047 : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right w663229 (mul_nonneg hη (sq_nonneg M))
  have w629055 : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right w663229 (mul_nonneg w646646 hε0)
  have w839076 : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right w432643 hε0
  have w670006 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have w085402 : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have w136445 : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem w158900 {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have w080042 := mul_le_mul_of_nonneg_left h3 ht
  have w773159 := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem w015389 {n : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : w553202 w886607 n E₁ E₂ A C ε δ) (I₀ : Finset v642603) (g : w328301) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    -v296260 p n A - v296260 p n C - δ ≤ w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) (g • w457746 W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := w615625 (W := W) (I₀ := I₀) (g := g) w512847
  rw [hg, w221861, w044525]
  have h1 := w828581 β.η (w628217.w220534 (w143928.v254319 (w702044 p) p) u) (w628217.w220534 (w143928.v254319 (w702044 p) p) (B.v480196 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [w044525] at h2 h3
  linarith

theorem w125490 (hw : w356041) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e S k i₀ n om) {w651553 w479881 : w131897 → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : w137023 w886607 n w651553 w479881 t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (w527560 : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 w651553 w479881 s L L')
    {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : w369767 (v908891 (v908891 w651553 w479881) Z))
    {I₀ : Finset v642603} {G : Subgroup w328301} [Fintype G] (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) (w : w250134 p W.M)
    (hz : w445844 I₀ η ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z))
    (w343787 : w225675 (w851296 W (w886509 I₀)) ≤ M) (w707145 : w225675 (w851296 W Z) ≤ M)
    (w601808 : ∀ s' : OnePoint (ZMod p), v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n) - 6 * η * M ^ 2 ≤
      w530770 (w851296 W (w886509 I₀)) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    w933820 I₀ G s t.toNNReal w θ ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ≤
      w933820 I₀ G s t.toNNReal w θ
          ((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) -
        t * w530770 T.β.η w + t * w225675 w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, w336062, w094024⟩ := w250976.1 w512847
  have w257914 : w369767 (v908891 L L') := w587673.w999350.w405995 hF hE
  obtain ⟨hL₁, hL₂, w410011⟩ := w250976.1 w257914
  have w846707 : 0 ≤ t := by linarith
  have w187204 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t w846707
  have w646646 : 0 ≤ M := by linarith
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.w390840 s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.w917391
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.w126749; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : w849085 n om :=
    ⟨h.w321324.1, h.w321324.2.1, h.w321324.2.2.1, fun m hm => h.w321324.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, w510453, haN⟩ := w094703 h
  have w234599 := (w431054 h).2.2.1
  obtain ⟨hpS, w569101, -, -⟩ := w585337 h
  have hqp : ∀ m, ∀ μ ∈ v383305 p, w571447 t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ w571447 t lam e om n m μ := fun m μ hμ =>
    (w903596 h m (w724165.w083076 hμ)).1
  have hca : ∀ m, ∀ μ ∈ v383305 p, om m μ ≤ w551851 om n m μ := fun m μ _ => by
    unfold w551851
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have w604278 : ∀ i μ, (w551851 om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (w466947 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (v799669 t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := w162517 h i μ
    have ho := h.w856438 i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold w551851
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold w466947
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : w225675 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ≤ 6 * M ^ 2 :=
    w669070 w886607 hw hM hn hnp w510453 hom (fun i μ => (w604278 i μ).1) (fun i μ => (w604278 i μ).2.1) w257914
  have w166715 : w225675 (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ≤ 6 * M ^ 2 :=
    w669070 w886607 hw hM hn hnp haN w234599 (fun i μ => (w604278 i μ).2.2.1) (fun i μ => (w604278 i μ).2.2.2) w257914
  have w830641 : ∀ {a : ℕ → ℝ → ℝ≥0}, w849085 n a → v050344 L (w255659 w886607 n a L) := fun ha =>
    ((w886607.w152097 hL₁).2 _ (w616143 w886607 ha)).2
  have w132863 : ∀ {a : ℕ → ℝ → ℝ≥0}, w849085 n a → v050344 L' (w255659 w886607 n a L') := fun ha =>
    ((w886607.w152097 hL₂).2 _ (w616143 w886607 ha)).2
  have hsum : w521195 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n (w466947 t lam e om n) L) := by
    rw [← w890105 w886607 w510453 haN hL₁]
    exact (w005909 w886607 (w307353.w236393 w510453 haN)).w252960 _ hL₁
  obtain ⟨hd, -, -⟩ := w986775 w410011 ((w005909 w886607 w510453).w252960 _ hL₁) ((w005909 w886607 haN).w252960 _ hL₁) hsum
    (w830641 w510453) (w830641 haN) (w132863 hom) (w132863 w234599)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, w849085 n a → w849085 n b → w521941 p n a b = w521941 p n b a := fun ha hb => by
    rw [← w589569 w886607 ha hb hL₁, ← w589569 w886607 hb ha hL₁, dist_comm]
  obtain ⟨w815496, hp2, w423175⟩ := w154282.w617739 (p := p) hw h
  have hD : dist (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ^ 2 = (v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) := by
    rw [hd, w589569 w886607 w510453 haN hL₁, w589569 w886607 hom w234599 hL₂, hp2, w423175, hdc w234599 hom, hdc haN w510453]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases w573381 : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [w573381]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => w573381 h.symm⟩
  have w775088 : v343061 (K := w702044 p) p s ≠ v343061 (K := w702044 p) p s' := fun h =>
    hs' ((v343061 (K := w702044 p) p).injective h).symm
  have hX2 : w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ^ 2 = (v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) := by
    rw [← w206583, w877101 w886607 hpS hpS w569101 w569101 (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ≤ 12 * M ^ 2 := by
    have h1 : dist (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ≤ w225675 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') + w225675 (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') := by
      have h0 := dist_triangle (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') 0 (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') = dist (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') :=
      (pow_left_inj₀ (w603083 _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have w636690 : w521195 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ∧ v050344 (v908891 w651553 w479881) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') := w569116.w838667 w886607 hpS w569101 hE s'
  have hYX : w530770 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') = w744351 p t lam e om n (w551851 om n) om := by
    rw [w427290 w886607 w510453 hom hpS w569101 hca hqp hE hF hs']
    unfold w744351
    have e2 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w551851 om n m ⊓ om m))
        (w883580.v036057 p (pS t lam e om n m - w571447 t lam e om n m)) =
        ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (om i)) (w883580.v036057 p (w161457 t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : w551851 om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, w551851, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have w990265 : w704569 L (v908891 w651553 w479881) ∧ w704569 L' (v908891 w651553 w479881) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', v957874, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have w319376 : v050344 (v908891 w651553 w479881) (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') :=
    (w140289 (v908891 w651553 w479881)).1.box _ (v050344.mono (w830641 w510453) w990265.1) _ (v050344.mono (w132863 hom) w990265.2)
  have w664578 : w530770 ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') = w530770 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') := by
    have h0 := (w986775 w094024.symm (w386961 w336062.1) w368836.w019281
      (by rw [w360789]; exact w386961 w336062.1) (w866599 w336062.1) ((w140289 Z).1.zero) w319376 w636690.2).2.1
    rw [w087532, zero_add, w305512] at h0
    rw [w661912 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w851296 W Z), h0]
  have w974735 : ∀ g : G, w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) T.β.η - T.β.η.v201174 ≤ t * (w744351 p t lam e om n (w551851 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁)) := by
    intro g
    have h2 := w145365 p w775088 (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) 0 T.β.w361703
    rw [w628217.w831344, w360789, add_zero] at h2
    have h3 := w628217.w024730 T.β.η (w628217.w220534 (w143928.v254319 (w702044 p) p) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)))) (v343061 (K := w702044 p) p s')
    rw [w628217.w714518, w044525 (T.β.η.v892529 _), w126598, w187204] at h3
    have h4 := w172161 (hG g g.2) hz θ (y := (T.β.η.v892529 (v343061 (K := w702044 p) p s')))
    have hfX : dist (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ≤ ε₁ := T.β.w390840 s'
    have h5 := (abs_le.1 (w366186 ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s'))).2
    have w911673 := (abs_le.1 (w366186 (w851296 W (w886509 I₀)) (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s'))).1
    have hnz : w225675 ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ≤ 6 * M ^ 2 + M := (w342624 _ _).trans (by linarith)
    have w581550 : w225675 (T.β.η.v892529 (v343061 (K := w702044 p) p s')) ≤ dist (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') := dist_triangle _ _ _
    have e1 : w225675 ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) * dist (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : w225675 (w851296 W (w886509 I₀)) * dist (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') ≤ M * ε₁ := mul_le_mul w343787 hfX dist_nonneg w646646
    have w694113 := w601808 s'
    rw [w664578, hYX] at h5
    have w033666 : w530770 (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)) (T.β.η.v892529 (v343061 (K := w702044 p) p s')) ≤ (w744351 p t lam e om n (w551851 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ w530770 (w851296 W (w886509 I₀)) (T.β.η.v892529 (v343061 (K := w702044 p) p s')) by linarith) w965683
      have w066881 := mul_le_mul_of_nonneg_left (show w225675 (T.β.η.v892529 (v343061 (K := w702044 p) p s')) ≤ w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have w894543 := mul_le_mul_of_nonneg_left w033666 w846707
    linarith
  have w800715 : ∀ g : G, t * (w744351 p t lam e om n (w466947 t lam e om n) (v799669 t lam e om n) - ε₁) + t * θ * (-v296260 p n (pS t lam e om n) - v296260 p n (w571447 t lam e om n) - δ) ≤
      w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) T.β.η - T.β.η.v201174 := by
    intro g
    have hr := T.w617739 s hs L L' hF
    simp only [w628217.w943908, Finset.sum_singleton] at hr
    rw [w658576, w658576]
    have c1 := w628217.w935685 T.β.η (v343061 (K := w702044 p) p s) (t.toNNReal • (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ t.toNNReal • w851296 W Z)
      (t.toNNReal • (θ • ((g : w328301) • w457746 W I₀)))
    have c2 := w628217.w935685 T.β.η (v343061 (K := w702044 p) p s) (t.toNNReal • (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L')) (t.toNNReal • w851296 W Z)
    have w903077 : 0 ≤ w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) (t.toNNReal • w851296 W Z)) T.β.η := by
      rw [w628217.w591086, w126598]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (v050344.w982659 (w866599 w336062.1) w336062.1))
    have hng : w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) (t.toNNReal • (θ • ((g : w328301) • w457746 W I₀)))) T.β.η =
        t * θ * w530770 (w628217.w220534 (w143928.v254319 (w702044 p) p) ((g : w328301) • w457746 W I₀)) T.β.η := by
      rw [w628217.w591086, w628217.w591086, w126598, w126598, w187204]
      ring
    have hn := w015389 w886607 T.β I₀ (g : w328301) w336062.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg w846707 w965683)
    linarith
  have w862949 := w615604 hX2 (w603083 _) hR hε0 hη w527560 w965683 w663229 hδ hM
  have hgb : ∀ g : G, w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) w ≤
      w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) w +
        (-(t * w530770 T.β.η w) + t * w225675 w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := w974735 g
    have hl := w800715 g
    have w795422 := w628217.w457008 (t.toNNReal • T.β.η) w (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)))
      (t.toNNReal • (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)))
    rw [w628217.w148742, w628217.w148742, w126598, w889675, w903466.v039638, w187204] at w795422
    have w223204 : dist (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)) (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)) ≤ dist (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') := by
      have a1 := w933315 ((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) (θ • ((g : w328301) • w457746 W I₀)) ((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) (θ • ((g : w328301) • w457746 W I₀))
      have a2 := w933315 (w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') (w851296 W Z) (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') (w851296 W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : w225675 T.β.η ≤ w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁ := by
      have w747348 := w628217.w024730 T.β.η T.β.η (v343061 (K := w702044 p) p s')
      rw [w206583, w206583] at w747348
      have w583709 : w225675 T.β.η ≤ w225675 (T.β.η.v892529 (v343061 (K := w702044 p) p s')) := (pow_le_pow_iff_left₀ (w603083 _) (w603083 _) two_ne_zero).1 w747348
      have w462446 : w225675 (T.β.η.v892529 (v343061 (K := w702044 p) p s')) ≤ dist (T.β.η.v892529 (v343061 (K := w702044 p) p s')) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') := dist_triangle _ _ _
      linarith [T.β.w390840 s']
    have w087246 : dist (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)) (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀)) ^ 2 ≤ (v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg w223204 2
    have w105579 : w225675 T.β.η ^ 2 ≤ (w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁) ^ 2 := pow_le_pow_left₀ (w603083 _) hnb 2
    have w098450 : t * (w744351 p t lam e om n (w466947 t lam e om n) (v799669 t lam e om n) - w744351 p t lam e om n (w551851 om n) om) = t * (v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) := by rw [w815496]
    have w358612 : t * ((v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') + ε₁))) ≤ w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) T.β.η -
        w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := w158900 w846707 w087246 w105579 w358612 w862949
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq w846707])
    have w344415 := mul_le_mul_of_nonneg_right hs1 (w603083 w)
    linarith
  unfold w933820
  calc (𝔼 g : G, w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w551851 om n) L ⊞₂ w255659 w886607 n om L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) w)
      ≤ 𝔼 g : G, (w628217.v748064 (v343061 (K := w702044 p) p s) (t.toNNReal • (((w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L') ⊞₂ w851296 W Z) ⊞₂ θ • ((g : w328301) • w457746 W I₀))) w +
          (-(t * w530770 T.β.η w) + t * w225675 w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end w883580
