module
public import P.M44270
public import P.M18810

public import P.M02170
public import P.M19510
public import P.M48031
public import P.M01333
public import P.M44260
public import P.M11484
public import P.M44270
public import P.M18810

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w052702

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

open Polynomial in
private theorem w466227 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {ε : ℝ} (hε : 0 < ε) {w499190 : ℝ≥0} (w378092 : 1 ≤ w499190)
    {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * w499190) (w499190 : ℝ) ⊆ 𝒥) (w743437 : 𝒥 ⊆ v383305 p)
    {U : Set ℝ} (hU : MeasurableSet U) (w455757 : U ⊆ Set.Ioc (ε * w499190) (w499190 : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / w499190) = e ∧ 0 < v593690 (μ / w499190))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : v617641} (w125360 : w108736.w688599 p f g e' t)
    (w681963 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((w555703 f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    w499190 * r * κ * w790473 p n (w908245 r U) + κ * (w625294 r : ℝ) * w499190 * ∫ μ in U, v593690 (μ / w499190) / μ ≤
      w530770 (v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k : Fin κ =>
               w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
        (w275559 S n (w908245 r U) Z t) := by
  have w971519 : (0 : ℝ) < w499190 := by
    have : (1 : ℝ) ≤ w499190 := by exact_mod_cast w378092
    linarith
  have w287389 : U ⊆ v383305 p := fun μ hμ => w743437 (hsub (w455757 hμ))
  have hT := fun v : Fin 3 => w108736.w926201 (p := p) hrn w117811 (w499190 * (v599770 v).toNNReal) (e' v)
  have w459568 : (fun x => w381257 Finset.univ fun k : Fin κ =>
      w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (v253188 (w812163 p x))) =
      fun x => w275559 S n (v993865 r r (w108736.w387158 (w499190 * (v599770 (w812163 p x)).toNNReal) (e' (w812163 p x)) 𝒥) +
        v993865 r r (w108736.w812868 (w499190 * (v599770 (w812163 p x)).toNNReal) (e' (w812163 p x)) 𝒥)) Z (v253188 (w812163 p x)) := by
    funext x
    rw [w275559, (hT (w812163 p x)).2.2.2.2.2.2.1]
  rw [w459568]
  obtain ⟨-, -, w375690, w749115, hσ, w097013⟩ := w108736.w332535 (n := n) hW hrn hU w287389 (hT 0).2.2.2.2.2.2.2.1
  have hB := w108736.w920361 S hW hp hn w512847 w125360 hσ w097013
    (fun v => v993865 r r (w108736.w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥))
    (fun v => v993865 r r (w108736.w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, w183652 p n (v993865 r r (w108736.w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥)) (w908245 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + w625294 r) / 2 *
        ∫ μ in U, (w108736.w387158 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (w108736.w332535 (n := n) hW hrn hU w287389 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, w362081 p n (v993865 r r (w108736.w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥)) (w908245 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - w625294 r) / 2 *
        ∫ μ in U, (w108736.w812868 (w499190 * (v599770 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (w108736.w332535 (n := n) hW hrn hU w287389 (hT v).2.2.2.2.2.2.2.2).2.1
  have w060308 := w108736.w061648 (w499190 := w499190) (by exact_mod_cast w971519) (b := ε * w499190) (mul_pos hε w971519) hU w455757
    (fun μ hμ => hsub (w455757 hμ)) he w681963 hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (w625294 r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left w060308 (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, w375690, w749115]
  convert hk using 1 <;> ring

theorem w489245 (hW : w883580.w356041) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (w747821 : 20 / ε < p) {w499190 : ℝ≥0} (w378092 : 1 ≤ w499190)
    {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * w499190) (w499190 : ℝ) ⊆ 𝒥) (w743437 : 𝒥 ⊆ v383305 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (w455757 : U ⊆ Set.Ioc ((w499190 : ℝ) / 2) w499190) (hD : ∀ μ ∈ U, 0 < v593690 (μ / w499190)) :
    w499190 * r * κ * w790473 p n (w908245 r U) + κ * (w625294 r : ℝ) * w499190 * ∫ μ in U, v593690 (μ / w499190) / μ ≤
      w530770 (v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k : Fin κ =>
               w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
        (w275559 S n (w908245 r U) Z (some 0)) := by
  have w971519 : (0 : ℝ) < w499190 := by
    have : (1 : ℝ) ≤ w499190 := by exact_mod_cast w378092
    linarith
  obtain ⟨w125360, w795580⟩ := w108736.w256254 hp
  have w585584 : U ⊆ Set.Ioc (ε * w499190) (w499190 : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (w455757 hμ).1, (w455757 hμ).2⟩
  refine w466227 S hW hp hn hrn w512847 hε w378092 w117811 hsub w743437 hU w585584 (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    w125360 (fun _ => le_rfl) ?_
  · funext v
    apply w954274
    have h1 := (w455757 hμ).1
    rw [lt_div_iff₀ w971519]
    linarith
  · rw [w795580]
    simp

theorem w000260 (hW : w883580.w356041) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (w747821 : 20 / ε < p) {w499190 : ℝ≥0} (w378092 : 1 ≤ w499190)
    {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * w499190) (w499190 : ℝ) ⊆ 𝒥) (w743437 : 𝒥 ⊆ v383305 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (w455757 : U ⊆ Set.Ioc (ε * w499190) (2 / 5 * w499190)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / w499190) = e)
    (hD : ∀ μ ∈ U, 0 < v593690 (μ / w499190)) :
    ∃ t : v617641, w499190 * r * κ * w790473 p n (w908245 r U) + κ * (w625294 r : ℝ) * w499190 * ∫ μ in U, v593690 (μ / w499190) / μ ≤
      w530770 (v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k : Fin κ =>
               w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
        (w275559 S n (w908245 r U) Z t) := by
  have w971519 : (0 : ℝ) < w499190 := by
    have : (1 : ℝ) ≤ w499190 := by exact_mod_cast w378092
    linarith
  have w585584 : U ⊆ Set.Ioc (ε * w499190) (w499190 : ℝ) := fun μ hμ =>
    ⟨(w455757 hμ).1, le_trans (w455757 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with w416294 | ⟨μ₀, hμ₀⟩
  · obtain ⟨w125360, w795580⟩ := w108736.w256254 hp
    refine ⟨some 0, w466227 S hW hp hn hrn w512847 hε w378092 w117811 hsub w743437 hU w585584 (e := fun _ => 1)
      (fun μ hμ => by rw [w416294] at hμ; exact absurd hμ (Set.notMem_empty μ)) w125360 (fun _ => le_rfl) ?_⟩
    rw [w795580]
    simp
  have hx : 0 < μ₀ / w499190 := div_pos (lt_trans (mul_pos hε w971519) (w455757 hμ₀).1) w971519
  have hex : ev (μ₀ / w499190) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / w499190)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / w499190)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have w828175 : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / w499190)⌋ + 3 := by rw [← hex]; exact w920148 _
  have w401818 : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), w828175, hd]
      ring
    exact_mod_cast this
  have w286148 : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := w103942 hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / w499190)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, w125360, hle, hsum'⟩ := w108736.w651498 hp (fun v => (e v).toNat) _ w401818 w286148
  refine ⟨t, w466227 S hW hp hn hrn w512847 hε w378092 w117811 hsub w743437 hU w585584 (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) w125360 (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * w555703 f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end w920300.Filter.w052702
