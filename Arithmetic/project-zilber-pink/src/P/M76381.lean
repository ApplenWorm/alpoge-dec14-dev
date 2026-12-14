module
public import P.M67300
public import P.M73033
public import P.M93284
public import P.M98249

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w620739 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ} (hlo : 0 < lo)
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ v383305 p, r ≤ a (n - 1) μ) (w652731 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (c m)) (w868153 U) +
        r * w254600 p (w868153 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n a L ⊞₂ w255659 S n c L') (w045069 S n N U m E₁ E₂) := by
  classical
  have w257914 := w954366.w999350.w291054 hE hF
  have hL : w369767 L := w369767.v206528 w257914
  have hL' : w369767 L' := w369767.snd w257914
  have hi : Indep L L' := w369767.v255836 w257914
  have hβ := w526436.w253548 n r
  have ha' := w526436.w644008 ha r
  have hb := w954366.w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w954366.w145082 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ ∧
      w398937 (m + 1) (w868153 U) (i + 1) μ ≤ w398937 m (w868153 U) i μ := by
    intro i μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : w255659 S n a L = w255659 S n (w398937 n (fun _ : ℝ => r)) L ⊞₂ w255659 S n (w526436.w586089 n r a) L := by
    rw [← w890105 S hβ ha' hL]
    exact congrFun (w530472 S fun i μ hμ => w526436.w443759 ha hra i μ hμ) L
  have w333658 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.w152097 hL).2 _ (w616143 S hβ (E := L))
  have fx' := (S.w152097 hL).2 _ (w616143 S ha' (E := L))
  have w035759 := (S.w152097 hL).2 _ (w616143 S ha (E := L))
  have w971534 := (S.w152097 hL').2 _ (w616143 S w333658 (E := L'))
  have w197121 := (S.w152097 hL').2 _ (w616143 S hc (E := L'))
  rw [hA] at w035759
  have w812489 := (w986775 hi fx.1 fx'.1 w035759.1 fx.2 fx'.2 w971534.2 w197121.2).2.2
  rw [w549911 S hL', w360789, w305512] at w812489
  have hsplit : w255659 S n a L ⊞₂ w255659 S n c L' = w255659 S n (w398937 n (fun _ : ℝ => r)) L ⊞₂
      (w255659 S n (w526436.w586089 n r a) L ⊞₂ w255659 S n c L') := by
    rw [hA, w812489]
  have w046396 := w628217.w935685 (ξ := w045069 S n N U m E₁ E₂) (s := v343061 (K := w702044 p) p v)
    (z := w255659 S n (w398937 n (fun _ : ℝ => r)) L) (z' := w255659 S n (w526436.w586089 n r a) L ⊞₂ w255659 S n c L')
  have w465220 := w084121 S hW hU hUI hlo w930454 hm hk hE w573381 hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := w478053 S hW hU hUI hm hk hE (w255659 S n (w526436.w586089 n r a) L ⊞₂ w255659 S n c L')
  have w128625 : 0 < N.card := by omega
  have w595136 : (0 : ℝ) < N.card := by exact_mod_cast w128625
  have hsum : (N.card : ℝ) * (v376252 p n (w526436.w586089 n r a + c) (w398937 m (w868153 U)) +
      ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w526436.w586089 n r a i ⊓ c i))
        (w883580.v036057 p (w398937 (m + 1) (w868153 U) i - w398937 m (w868153 U) i))) ≤
      ∑ w ∈ N, w530770 (w255659 S n (w526436.w586089 n r a) L ⊞₂ w255659 S n c L')
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => w530770 (w255659 S n (w526436.w586089 n r a) L ⊞₂ w255659 S n c L')
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w)) _
      (fun w _ => w566930 S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have w728969 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr w595136).le
  rw [← mul_assoc, inv_mul_cancel₀ w595136.ne', one_mul] at w728969
  have w430034 := w526436.w305638 hW hU hUI ha hc hm hra w652731
  rw [hsplit]
  linarith [w046396, w465220, hgen, w728969, w430034]


theorem w207470 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ} (hlo : 0 < lo)
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (c m)) (w868153 U) +
        θ * w025060 p (w868153 U) (w868153 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n a L ⊞₂ w255659 S n c L') (w045069 S n N U m E₁ E₂) := by
  rw [w526436.w857740 hW hU hUI ha hc hm]
  exact w617434 S hW hU hUI hlo w930454 hm hk hE w573381 hF ha hc hac hθ w236188


end w883580.Cone.w307353
