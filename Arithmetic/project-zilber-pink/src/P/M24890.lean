module
public import P.M74610
public import P.M67832
public import P.M12300
public import P.M78575
public import P.M42796
public import P.M68164
public import P.M01645
public import P.M90789
public import P.M52599
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w094034
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w143267 {p : ℕ} [Fact p.Prime] {W : w630197 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    w926984 p (Finset.univ.image fun v => ((c v : w702044 p) : OnePoint (w702044 p)))
        (fun s => if h : ∃ v, ((c v : w702044 p) : OnePoint (w702044 p)) = s then x (c h.choose) else 0) OnePoint.infty =
      v812354 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (w072395 x) OnePoint.infty := by
  have w645393 : Function.Injective (algebraMap (ZMod p) (w702044 p)) := (algebraMap (ZMod p) (w702044 p)).injective
  have hcast : ∀ n : ℤ, v343061 (K := w702044 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : w702044 p) : OnePoint (w702044 p)) := by
    intro n
    simp [v343061, map_intCast]
  have hinf : v343061 (K := w702044 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold v812354
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (v343061 (K := w702044 p) p) =
      Finset.univ.image fun v => ((c v : w702044 p) : OnePoint (w702044 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply w771558
  intro v w573381
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
  have hex : ∃ i', ((c i' : w702044 p) : OnePoint (w702044 p)) = ((c i : w702044 p) : OnePoint (w702044 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : w702044 p)) = (c i : w702044 p) := OnePoint.coe_injective hex.choose_spec
    apply w645393
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (v343061 (K := w702044 p) p) ((c i : w702044 p) : OnePoint (w702044 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective _
  simp only [hinv, w072395, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem w236955 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, w849085 n (a k)) {F : w131897 → κ → ZMod (p ^ n)} (hF : w369767 F) :
    Cone.v896483 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.v896483 S n a F := by
  have hU := (w834876 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hU.2 (x := fun k => w255659 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.w005909 S (ha k)).w252960 _ (hU.1 k), (Cone.w005909 S (ha k)).eqv.v062926 (hU.1 k)⟩
  have h := w209780.w200271 e.toEmbedding (t := Finset.univ) (u := fun k => w255659 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem w116315 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T w139207 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, w849085 n (b i)) (w015969 : 1 ≤ w139207)
    (w536209 : ∀ i m μ, (b i m μ : ℝ) ≤ w139207) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), w501155) m μ ≤ b (none, w501155) m μ ∧
      b (none, w501155) (m + 1) μ ≤ b (some (.inr j), w501155) m μ) {k : ℕ} (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / k ≤ (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ∧
      (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (w833458 : ∀ v, dist (w.v040221 P (z v))
      (w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.v040221 P x) (w.v886128.v896483 P n (b ∘ Equiv.swap (none, w501155) (some (.inr j), w501155)) E) ≤ e) :
    dist (w926984 (P : ℕ) (Finset.univ.image fun v => ((c v : w637941 P) : OnePoint (w637941 P)))
        (fun s => if h : ∃ v, ((c v : w637941 P) : OnePoint (w637941 P)) = s then w.v040221 P (z h.choose) else 0)
        OnePoint.infty)
      (w.v040221 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * w139207 * T + k * e := by
  classical
  have := (w.core P).dense
  have w532320 : 0 < k := by omega
  have hij : ((none, w501155) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), w501155) := by simp
  set x' : ℤ → (w.core P).W'.M.F := w839212 (w.sys P h7) n b E (none, w501155) (some (.inr j), w501155) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have w814082 : OnePoint.infty ∉ N := by
    simp [hN]
  have w809222 : 3 ≤ N.card := hNcard ▸ hk
  have w427851 : ∀ m μ, (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / N.card ≤ (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ∧
      (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact w328243 m μ hd
  have w354103 : 0 < w139207 := by linarith
  have hw := w970150 (w.sys P h7) b N w.w012600 hT hn hij hcard hb w536209 hsupp hint w814082 w809222 w427851 w354103 E hE
  have hinf := w145539 (w.sys P h7) b N w.w012600 hT hn hij hcard hb w536209 hsupp hint w814082 w809222 w427851
    w354103 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have w266278 : ∀ s : ℤ, w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).v133105 (x' s) := by
    intro s
    rw [w883580.w178017.w190463 w.v886128 P h7]
    rfl
  set N' : Finset (OnePoint (w637941 P)) := Finset.univ.image fun v => ((c v : w637941 P) : OnePoint (w637941 P)) with hN'
  set y : OnePoint (w637941 P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : w637941 P) : OnePoint (w637941 P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.v896483 (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, w501155) (some (.inr j), w501155) α) ω) with w140021
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (w833458 ⟨0, w532320⟩)
  have e1 : dist (w926984 (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : w637941 P) : OnePoint (w637941 P)) = s then w.v040221 P (z h.choose) else 0)
      OnePoint.infty) (w926984 (P : ℕ) N' (fun s => (w.core P).v133105 (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (w228926 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v w573381
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
          have hex : ∃ i', ((c i' : w637941 P) : OnePoint (w637941 P)) = ((c i : w637941 P) : OnePoint (w637941 P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← w266278]
          exact w833458 _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (w926984 (P : ℕ) N' (fun s => (w.core P).v133105 (y s)) OnePoint.infty)
      ((w.core P).v133105 ((k : ℝ≥0) • M₀)) ≤ 2 * w139207 * T := by
    have hh : w926984 (P : ℕ) N' (fun s => (w.core P).v133105 (y s)) OnePoint.infty =
        (w.core P).v133105 (w926984 (P : ℕ) N' y OnePoint.infty) :=
      w761758 (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).w553964 Unit)
    have hR' : w926984 (P : ℕ) N' y OnePoint.infty = v812354 (P : ℕ) N (w072395 x') OnePoint.infty :=
      w143267 c hc x' hcong
    rw [hh, (w.core P).w188693.dist_eq, hR']
    exact hinf
  have w694113 : dist ((w.core P).v133105 ((k : ℝ≥0) • M₀)) (w.v040221 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).v133105 ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).v133105 M₀ := by
      simp only [Core.v133105]
      exact w322504.w919229 _ _ _ _
    have w795422 := w236955 (w.sys P h7) (Equiv.swap (none, w501155) (some (.inr j), w501155))
      (a := b ∘ Equiv.swap (none, w501155) (some (.inr j), w501155)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at w795422
    have hM : (w.core P).v133105 M₀ = w.v886128.v896483 P n (b ∘ Equiv.swap (none, w501155) (some (.inr j), w501155)) E := by
      rw [w883580.w178017.w190463 w.v886128 P h7, w140021, w795422]
      rfl
    rw [hi, w.w048352 P, w903466.v039638, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (w926984 (P : ℕ) N' (fun s => (w.core P).v133105 (y s)) OnePoint.infty)
        ((w.core P).v133105 ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * w139207 * T + k * e := by linarith

end w883580.Field.v690086.w094034
