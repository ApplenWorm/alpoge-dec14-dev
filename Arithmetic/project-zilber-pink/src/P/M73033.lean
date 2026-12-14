module
public import P.M91076
public import P.M16766
public import P.M58996
public import P.M03426
public import P.M78649
public import P.M82234

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w883580.w530933 w883580.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

private theorem w972857 (hn : 0 < n) (x y : ZMod (p ^ n)) : w117678 p 0 (x * y) = w117678 p 0 x * w117678 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [w580187, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem w708034 (hn : 0 < n) (x y : ZMod (p ^ n)) : w117678 p 0 (x + y) = w117678 p 0 x + w117678 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [w580187, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem w977721 (hn : 0 < n) (x y : ZMod (p ^ n)) : w117678 p 0 (x - y) = w117678 p 0 x - w117678 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [w580187, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem w193013 (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : w117678 p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := w972857 hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, w580187, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem w773667 {X Y : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    w369767 (v908891 (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine w369767.w461396 h fun ω ω' => ?_
  simp only [v908891, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem w536483 {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    w369767 (v908891 (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', w557112⟩ := w008232 g hg E₁ E₂ (0 : ZMod p)
  have h := w773667 (w418397 (p := p) hE (0 : ZMod p)).1 w557112
  rw [show v957874 (g 0) ![E₁, E₂] = _ from funext hL, show v957874 (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem w894191 (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) (hy : w849085 n y)
    (hyx : ∀ i, ∀ μ ∈ v383305 p, y i μ ≤ x i μ) (hb : w849085 n b) (he : w849085 n e)
    (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ w999350 E₁ E₂ w (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])) :
    w530770 (w255659 S n x (v957874 (g 0) ![E₁, E₂]) ⊞₂ w255659 S n y (v957874 (g 1) ![E₁, E₂])) (w372404 S n b e E₁ E₂ w) =
      v376252 p n x e + v376252 p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', w557112⟩ := w008232 g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply w855368
    intro h0
    apply hw
    have hα : w117678 p 0 α ≠ 0 := by
      intro hα0
      apply w193013 hn w557112
      rw [w977721 hn, w972857 hn, w972857 hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, w708034 hn, w972857 hn, w972857 hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := w339665 E₁ E₂ w with hX
  set Y := w734374 E₁ E₂ w with hY
  have hXY : w369767 (v908891 X Y) := (w418397 hE w).1
  obtain ⟨Δ, hΔ⟩ := w557112
  rw [show v957874 (g 0) ![E₁, E₂] = _ from funext hL, show v957874 (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : w131897 → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : w131897 → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with w827815
  have w600442 : w369767 (v908891 X Λ) := by
    have h := w773667 hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have w081631 : w369767 (v908891 Λ' Λ) := by
    refine w773667 hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have w984185 : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have w619349 : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * w619349
  have s1 := w356145 S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) w081631
  rw [w984185] at s1
  have w022697 : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := w356145 S he hb 0 (fun m μ hμ => by simpa using w758808 m μ hμ) hβ.unit α hXY.swap
  rw [w022697] at s2
  have w745081 : w372404 S n b e E₁ E₂ w = w255659 S n e Λ ⊞₂ w255659 S n b X := by
    show w255659 S n b X ⊞₂ w255659 S n e Y = _
    rw [w661912, s2]
  rw [w745081, w661912 (w255659 S n x Λ) (w255659 S n y Λ'), ← s1, w661912 (w255659 S n y X)]
  have hU : w369767 (v908891 Λ X) := w600442.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : w131897 → ZMod (p ^ n)}, w849085 n d → w369767 Z →
      w521195 (w255659 S n d Z) ∧ v050344 Z (w255659 S n d Z) := fun hd w512847 => (S.w152097 w512847).2 _ (w616143 S hd)
  have hxe : w521195 (w255659 S n x Λ ⊞₂ w255659 S n e Λ) :=
    ((S.w152097 hU.v206528).2 _ (Cone.box (w616143 S hx) (w616143 S he))).1
  rw [(w986775 hU.v255836 (fix hx hU.v206528).1 (fix he hU.v206528).1 hxe (fix hx hU.v206528).2 (fix he hU.v206528).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, w789026 S hx he hU.v206528, w789026 S hy hb hU.snd]

omit [W.IsDense] in
private theorem w496677 (d : ℕ → ℝ → ℝ≥0) (F : w131897 → ZMod (p ^ 0)) : w255659 S 0 d F = 0 := by
  simp [w255659, w381257]

private theorem w098381 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (v376252 p n (w398937 (max j j') (w729883 p a c j j')) e + v376252 p n (w398937 (min j j') (w729883 p a c j j')) b) =
      v376252 p n (a + c) e + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (b m - e m)) := by
  exact w574608 ha hc hb he w758808 (fun i μ => w951710 ha hc i μ) (fun i μ => w815116 ha hc i μ)
    (fun i μ => w009981 ha hc i μ)

private theorem w402096 {x y : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) (hy : w849085 n y)
    (hyx : ∀ i, ∀ μ ∈ v383305 p, y i μ ≤ x i μ) (hb : w849085 n b) (he : w849085 n e)
    (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    v376252 p n x e + v376252 p n y b ≤
      w530770 (w255659 S n x (v957874 (g 0) ![E₁, E₂]) ⊞₂ w255659 S n y (v957874 (g 1) ![E₁, E₂])) (w372404 S n b e E₁ E₂ w) := by
  have w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [v376252, Finset.range_zero, Finset.sum_empty, add_zero, w372404, w501155]
    rw [w496677 S, w496677 S, w496677 S, w496677 S, w305512]
    simp
  by_cases hF : w999350 E₁ E₂ w (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])
  · rw [w685585 S hb he hint hE hF]
    have hU := w536483 hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : w131897 → ZMod (p ^ n)}, w849085 n d → w369767 Z →
        w521195 (w255659 S n d Z) ∧ v050344 Z (w255659 S n d Z) := fun hd w512847 => (S.w152097 w512847).2 _ (w616143 S hd)
    have hxb : w521195 (w255659 S n x (v957874 (g 0) ![E₁, E₂]) ⊞₂ w255659 S n b (v957874 (g 0) ![E₁, E₂])) :=
      ((S.w152097 hU.v206528).2 _ (Cone.box (w616143 S hx) (w616143 S hb))).1
    rw [(w986775 hU.v255836 (fix hx hU.v206528).1 (fix hb hU.v206528).1 hxb (fix hx hU.v206528).2 (fix hb hU.v206528).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, w789026 S hx hb hU.v206528, w789026 S hy he hU.snd]
    exact w716865 hx hy hb he hyx w758808
  · exact (w894191 S hn hx hy hyx hb he w758808 hE g hg hF).ge

private theorem w963889 (ha : w849085 n a) (hc : w849085 n c) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    (w381257 (Finset.range (n + 1)) fun j => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j E) =
      w255659 S n a E := by
  have hγ : ∀ j j', w727035 p (w729883 p a c j j') := w405529 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), w727035 p γ → l ≤ n → ∀ E : w131897 → ZMod (p ^ n),
      Cone (S.w083519 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.w152097 hE).1
  rw [w179350 hK (g := fun j => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j E) n
    fun j hj => w517659 hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [w352282.w131576 (s := Finset.range (n + 1)) (u := fun j' => S.G (w729883 p a c 0 j') n 0 E)
    fun j' _ => S.w006941 (hγ _ _) hE, w305512]
  unfold w255659
  refine w080701.w660159 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [w320099 ha hc m, S.w196861 (fun j' _ => hγ _ _) (by omega) hE]

private theorem w347914 (ha : w849085 n a) (hc : w849085 n c) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    (w381257 (Finset.range (n + 1)) fun j => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j' E) =
      w255659 S n c E := by
  have hγ : ∀ j j', w727035 p (w729883 p a c j j') := w405529 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), w727035 p γ → l ≤ n → ∀ E : w131897 → ZMod (p ^ n),
      Cone (S.w083519 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.w152097 hE).1
  rw [w814369 hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (w729883 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [w179350 hK (g := fun j' => w381257 (Finset.range (n + 1)) fun j => S.G (w729883 p a c j j') n j' E) n
    fun j' hj' => w517659 hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [w352282.w131576 (s := Finset.range (n + 1)) (u := fun j => S.G (w729883 p a c j 0) n 0 E)
    fun j _ => S.w006941 (hγ _ _) hE, w305512]
  unfold w255659
  refine w080701.w660159 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [w663929 ha hc m, S.w196861 (fun j _ => hγ _ _) (by omega) hE]

private theorem w791534 (ha : w849085 n a) (hc : w849085 n c) {L L' : w131897 → ZMod (p ^ n)}
    (hU : w369767 (v908891 L L')) :
    w255659 S n a L ⊞₂ w255659 S n c L' = w381257 (Finset.range (n + 1)) fun j => w381257 (Finset.range (n + 1))
      fun j' => S.G (w729883 p a c j j') n j L ⊞₂ S.G (w729883 p a c j j') n j' L' := by
  obtain ⟨ℒ, w900957, h₁, h₂⟩ := w740561 S hU
  have hγ : ∀ j j', w727035 p (w729883 p a c j j') := w405529 ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (w729883 p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (w729883 p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← w963889 S ha hc hU.v206528, ← w347914 S ha hc hU.snd,
    ← w062227.w761187 w900957 (fun j hj => w517659 w900957 fun j' _ => m₁ j hj j')
      (fun j _ => w517659 w900957 fun j' hj' => m₂ j' hj' j)]
  refine w080701.w660159 fun j hj => ?_
  exact (w062227.w761187 w900957 (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem w335644 (ha : w849085 n a) (hc : w849085 n c) (j j' : ℕ) :
    w883580.v036057 p (w729883 p a c j j') = w729883 p a c j j' := by
  funext μ
  rw [w890355]
  split_ifs with hμ
  · rfl
  · exact ((w405529 ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem w003311 {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : w849085 n (w398937 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold w398937; split_ifs
    · exact hm
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB μ
    · simp
  · unfold w398937; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold w398937; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem w093220 {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    w398937 j' γ i μ ≤ w398937 j γ i μ := by
  unfold w398937; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem w566930 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    v376252 p n (a + c) e + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (b m - e m)) ≤
      w530770 (w255659 S n a L ⊞₂ w255659 S n c L') (w372404 S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := w536483 hE g hg
  have w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [w791534 S ha hc hU, w044525, ← w098381 ha hc hb he w758808]
  refine le_trans ?_ (w667358 _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (w667358 _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have w418518 : Measurable (w729883 p a c j j') := (w405529 (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have w700477 : ∀ μ, w729883 p a c j j' μ ≤ B := fun μ =>
    calc w729883 p a c j j' μ ≤ w438653 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ w438653 p a c 0 μ := w502081 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [w438653, ↓reduceIte]
        exact max_le_max ((w924496 _ μ).trans (hA 0 μ)) ((w924496 _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : w131897 → ZMod (p ^ n)}, k ≤ n → w369767 F →
      S.G (w729883 p a c j j') n k F = w255659 S n (w398937 k (w729883 p a c j j')) F := fun hk hF => by
    rw [w147298 S w418518 ⟨B, w700477⟩ hk hF, w335644 ha hc]
  rw [w044525, hbl (by omega) hU.v206528, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact w402096 S (w003311 w418518 w700477 (by omega)) (w003311 w418518 w700477 (by omega))
      (fun i μ _ => w093220 h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, w661912]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact w402096 S (w003311 w418518 w700477 (by omega)) (w003311 w418518 w700477 (by omega))
      (fun i μ _ => w093220 h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem w427290 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (hca : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)}
    (hF : w999350 E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    w530770 (w255659 S n a L ⊞₂ w255659 S n c L') (w372404 S n b e E₁ E₂ w) =
      v376252 p n (a + c) e + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [v376252, Finset.range_zero, Finset.sum_empty, add_zero, w372404, w501155]
    rw [w496677 S, w496677 S, w496677 S, w496677 S, w305512]
    simp
  have hnot : ¬ w999350 E₁ E₂ w (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, w815067⟩ := w346842 (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := w278127 (w418397 (p := p) hE v).1 0 1
    have w456038 := hu ω
    have w475049 := hu' ω
    have hz : w117678 p 0 (0 : ZMod (p ^ n)) = 0 := by simp [w580187]
    rw [h1, hz, mul_zero] at w456038
    rw [w815067] at w475049
    simp only [h1, h2, mul_one, mul_zero, add_zero] at w475049
    rw [w456038] at w475049
    exact (mul_ne_zero u'.ne_zero (w193013 hn β.isUnit)) w475049.symm
  rw [w894191 S hn ha hc hca hb he w758808 hE g hg hnot]
  exact w626805 ha hc hb he hca w758808

end w883580.Cone
