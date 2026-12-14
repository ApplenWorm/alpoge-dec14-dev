module
public import P.M90789
public import P.M82234

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

theorem w299219 (ha : w849085 n a) (hb : w849085 n b) (h : ∀ i, ∀ μ ∈ v383305 p, a i μ ≤ b i μ) :
    Le (w255659 S n a) (w255659 S n b) := by
  have hs := Order.w336125 S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact w695525.w860638.1 hs

theorem w230951 (ha : w849085 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ v383305 p, a 0 μ ≤ ϱ) :
    Le (w255659 S n a) fun E => ϱ • w851296 W E := by
  have w465220 := Order.w447364 ha
  have w700477 : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have w469651 : w727035 p (w883580.v036057 p (a 0)) := Order.w136054 (ha.1 0) w700477
  have h1 : Le (w255659 S n a) (w255659 S n (w398937 n (a 0))) := by
    refine w299219 S ha w465220 fun i μ _ => ?_
    unfold w398937
    split_ifs with hi
    · exact Order.w910524 ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (w255659 S n (w398937 n (a 0))) fun E => ϱ • w851296 W E := by
    intro E E' hE
    have hsum : w369767 (fun ω => E ω + E' ω) := (w369767.w153800 hE id).v206528
    rw [w147298 S (ha.1 0) w700477 le_rfl hsum, w147298 S (ha.1 0) w700477 le_rfl hE.v206528]
    refine S.w862361 w469651 (fun μ => ?_) le_rfl E E' hE
    rw [Order.w890355]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (w005909 S ha).eqv (w005909 S w465220) ((w236607 (W := W)).eqv.smul ϱ) h1 h2

theorem w356145 (ha : w849085 n a) (hc : w849085 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ v383305 p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) :
    w255659 S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ w255659 S n c E' =
      w255659 S n a E ⊞₂ w255659 S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, w865065 S ha β (w695525.w089268 hE _).v206528]
  exact Order.w336125 S ha hc i h _ E E' hE

theorem w465249 {Δ : Type} {Z : w131897 → Δ} (κ : Δ → ZMod (p ^ n)) (ha : w849085 n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ v383305 p, a 0 μ ≤ ϱ) (hE : w369767 E) (hi : Indep E Z) :
    w255659 S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • w851296 W Z = w255659 S n a E ⊞₂ ϱ • w851296 W Z :=
  w548543 (w005909 S ha).eqv (w230951 S ha h) hE hi κ

theorem w575372 (ha : w849085 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ v383305 p, a 0 μ ≤ ϱ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (h₁ : w369767 E₁) (h₂ : w369767 E₂) :
    dist (w255659 S n a E₁) (w255659 S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := v974137 (w005909 S ha).eqv (v171196.1 (w230951 S ha h)) h₁ h₂
  simpa using hm

theorem w877101 (ha : w849085 n a) (hb : w849085 n b) (hc : w849085 n c) (he : w849085 n e)
    (hca : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ) (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w530770 (w372404 S n a c E₁ E₂ v) (w372404 S n b e E₁ E₂ v) = v376252 p n a b + v376252 p n c e := by
  obtain ⟨hL, -, -⟩ := w418397 (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : w131897 → ZMod (p ^ n)}, w849085 n d → w369767 X →
      w521195 (w255659 S n d X) ∧ v050344 X (w255659 S n d X) := fun hd hX => (S.w152097 hX).2 _ (w616143 S hd)
  have hab : w521195 (w255659 S n a (w339665 E₁ E₂ v) ⊞₂ w255659 S n b (w339665 E₁ E₂ v)) :=
    ((S.w152097 hL.v206528).2 _ (Cone.box (w616143 S ha) (w616143 S hb))).1
  unfold w372404 w501155
  rw [(w986775 hL.v255836 (fix ha hL.v206528).1 (fix hb hL.v206528).1 hab (fix ha hL.v206528).2 (fix hb hL.v206528).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, w789026 S ha hb hL.v206528, w789026 S hc he hL.snd]

private theorem w564988 (ha : w849085 n a) (hc : w849085 n c) (hca : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    w372404 S n a c E₁ E₂ v = w255659 S n a (w339665 E₁ E₂ v) ⊞₂ w255659 S n c (w339665 E₁ E₂ w) ∧
      w369767 (v908891 (w339665 E₁ E₂ v) (w339665 E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := w418397 (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.w346842 (E₁ := E₁) (E₂ := E₂) hvw
  have hs := w356145 S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold w372404 w501155
    rw [w661912, ← hs, ← hw, w661912]
  · rw [hw]
    exact (w695525.w440379 hL.swap β χ).swap

theorem w299849 (ha : w849085 n a) (hb : w849085 n b) (hc : w849085 n c) (he : w849085 n e)
    (hca : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ) (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    w530770 (w372404 S n a c E₁ E₂ v) (w372404 S n b e E₁ E₂ w) = v376252 p n a e + v376252 p n c b := by
  obtain ⟨h₁, hU⟩ := w564988 S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := w564988 S hb he w758808 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : w131897 → ZMod (p ^ n)}, w849085 n d → w369767 X →
      w521195 (w255659 S n d X) ∧ v050344 X (w255659 S n d X) := fun hd hX => (S.w152097 hX).2 _ (w616143 S hd)
  have hae : w521195 (w255659 S n a (w339665 E₁ E₂ v) ⊞₂ w255659 S n e (w339665 E₁ E₂ v)) :=
    ((S.w152097 hU.v206528).2 _ (Cone.box (w616143 S ha) (w616143 S he))).1
  rw [h₁, h₂, w661912 (w255659 S n b _),
    (w986775 hU.v255836 (fix ha hU.v206528).1 (fix he hU.v206528).1 hae (fix ha hU.v206528).2 (fix he hU.v206528).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, w789026 S ha he hU.v206528, w789026 S hc hb hU.snd]

theorem w532463 (ha : w849085 n a) (hb : w849085 n b) (hc : w849085 n c) (he : w849085 n e)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w372404 S n (a + b) (c + e) E₁ E₂ v = w372404 S n a c E₁ E₂ v ⊞₂ w372404 S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := w418397 (p := p) hE v
  obtain ⟨ℒ, w900957, h₁, h₂⟩ := Order.w740561 S hL
  unfold w372404 w501155
  rw [w890105 S ha hb hL.v206528, w890105 S hc he hL.snd]
  exact w352282.w062227.w573246 w900957 (h₁ _ (w616143 S ha)) (h₁ _ (w616143 S hb)) (h₂ _ (w616143 S hc))
    (h₂ _ (w616143 S he))

theorem w714012 (ha : w849085 n a) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w372404 S n a a E₁ E₂ v = w372404 S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : w339665 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [w339665]
  have w918091 : w734374 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold w372404 w501155
  rw [h0, w918091]
  rcases v with _ | v
  · exact w661912 _ _
  · have hs := w356145 S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [w339665, w734374] using hs

theorem w896503 (ha : w849085 n a) (hc : w849085 n c) (h : ∀ m, ∀ μ ∈ v383305 p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {v v' : ℤ} (w573381 : (v : ZMod p) = v') :
    w255659 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ =
      w255659 S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 w573381
  have hs := w356145 S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (w695525.w089268 hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end w883580.Cone
