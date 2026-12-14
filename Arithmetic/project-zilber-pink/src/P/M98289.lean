import P.M40798
import P.M20122

noncomputable section
namespace w439130.v274497
open w357961 NumberField Module w351061 Height w439130.V w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.v817492
open w439130.w906888.w487073
open w439130.w966260.Core (v827334)
open Fintype (card)

private theorem w938902 {a : ℕ} {G : ℕ → ℕ} (h : w976274 a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold w522146
  have w306891 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) w306891

private theorem w209024 {a : ℕ} {G : ℕ → ℕ} (h : w976274 a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem w496146 {a : ℕ} {G : ℕ → ℕ} (h : w976274 a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (w209024 h _))

private theorem w065811 {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (w313712 : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, w313712]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem w083857 {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (w513829 : Y * z ≤ J) : z ≤ ρ * J := by
  have w401770 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY w401770) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left w513829 w401770

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w727055 {F : Type} [Field F] [NumberField F] (x y : F) :
    w351061.ht (x - y) ≤ Real.log 2 + w351061.ht x + w351061.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold w351061.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : v827334 γ s Φ B} {g g₁ : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g₁) : w674945 g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, v992012 g P → v992012 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, w596923 g q → w596923 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem w344077 {γ ι ζ φ : Type} {𝒜 : w439130.V.v748001 γ ι ζ φ} {g g₁ : ℕ}
    (h : w420545 g 𝒜) (hg : g ≤ g₁) : w420545 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, v992012 g P → v992012 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, w596923 g q → w596923 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem w596795 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : v995985 Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.v074912 g) (hg : g ≤ g₁) : 𝒞.v074912 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem w527522 : w439130.v274497.w312931 := by
  intro w630835 sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ w513829 w277847 hI w167635 w573381 hu hinf hfin horder
  have w350180 := step.1
  set d := finrank ℚ F with w760176
  obtain ⟨D, w536993, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with w749989
  obtain ⟨w654637, -⟩ := hvalid.2.2
  have w633204 := hsize.1
  set N := G g with hN
  have w469849 : g ≤ N := (by omega : g ≤ a + g + 2).trans (w209024 w350180 g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (w209024 w350180 g)
  have w579747 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have w369194 : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [w749989]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := w938902 w350180 N
    omega
  set M := G (G N) with hM
  have w495959 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (w209024 w350180 _)
  set E := G (g + b) with hE
  have w802460 : E ≤ M := w350180.1 (by omega)
  have w090448 : g < E := (by omega : g < a + (g + b) + 2).trans_le (w209024 w350180 _)
  set g' := G M with hg'
  have w526808 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (w209024 w350180 _)
  have w022956 := w938902 w350180 M
  have w432643 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have w765482 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have w240261 : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have w046593 : G g' ≤ G' g := by
    have w620640 := w496146 w350180 (by norm_num : 5 ≤ 9) g
    exact w620640.trans (step.2 g)
  have w536701 : E ≤ G' g := by
    have w728164 : G^[3] g ≤ G^[9] g := w496146 w350180 (by norm_num) g
    exact w802460.trans (w728164.trans (step.2 g))
  obtain ⟨𝒜, hcov, w553300, w183807, w557215⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (w984947 hvalid.2.2 (by omega)) (w596795 hsize (by omega)) (by omega)
  have hcov' : w420545 g' 𝒜 := w344077 hcov ((w350180.1 hg₁).trans (by omega))
  have w168086 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', w094771 I c' → w393499 𝒜 p n E E c' :=
    fun p _ hp c' hc' => w183807 p n E c' (hD b p hp c' hc' (hgen p (w090448.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with w328731
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [w328731]; exact_mod_cast this
  have w146387 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, w857340⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (w553300 I hvalid.1) w168086 w240261 hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ w146387.ne').symm)
  obtain ⟨-, hinv, w432456, -, -⟩ := hvalid.1 F c t ϑ v hI w167635.1 w167635.2.1 w167635.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have w370961 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI w167635.1 w167635.2.1 w167635.2.2).1
  have w961853 : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w176204 : ∀ f, 𝒞.w464261 v u f ≠ 0 := fun f => mul_ne_zero (w961853 _) (Units.ne_zero _)
  obtain ⟨hD0, w547309, hz, hβ⟩ := w557215 F c t ϑ v u w167635
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, w351366⟩ := w630835 F
  have w831488 : 1 ≤ w067547 (G' g) F := (w351366 (G' g)).1
  have w898562 : w067547 (G g') F ≤ w067547 (G' g) F := (w351366 (G g')).2.2 _ w046593
  have w376242 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have w722820 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ w376242
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le w722820 w831488
    linarith
  have w632629 : 0 ≤ J := by linarith
  have w966046 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ w376242 w046593
  have w579870 : (0 : ℝ) < d := by rw [w760176]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w564648 : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [w328731]; linarith) w632629
  have w302145 : 1 * (d : ℝ) * J ≤
      w136331 (fun f => w930919 c x ϑ (𝒜.β f) / w021680 c x 𝒜.D) a' b' := by
    have w990265 : (fun f => w930919 c x ϑ (𝒜.β f) / w021680 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.w464261 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [w990265, v756704.w833399 (fun f : ψ × Φ => 𝒞.w464261 v u f.1) (fun f => v f.2)
      (fun f => w176204 _) (fun f => w961853 _) b D a' b']
    have hS : w136331 (fun f : ψ × Φ => 𝒞.w464261 v u f.1) a' b' = w136331 (𝒞.w464261 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ w136331 (fun f : ψ × Φ => v f.2) a' b' := by
      have := v756704.w985851 sizes v w961853 y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := w573381 f
        rw [w351061.ht, ← w760176, div_le_iff₀ w579870] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have w457901 : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [w749989]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * w136331 (𝒞.w464261 v u) f₀ f₁ := by
      rw [w457901]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * w136331 (𝒞.w464261 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * w136331 (𝒞.w464261 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * w136331 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : w067547 (G g') F ≤ ρ * J :=
    w083857 w966046 hXY hρ (by linarith [(w351366 (G g')).1])
      ((mul_le_mul_of_nonneg_left w898562 (by positivity)).trans w513829)
  have w549761 : ∀ j, w351061.ht (c j) ≤ ρ * J :=
    fun j => w083857 w966046 hXY hρ (w552000 _) (w277847 j)
  have hxC : ∀ l, w351061.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change w351061.ht (t i) ≤ C * J
      rw [← w432456 i]
      exact (w573381 _).trans w564648
    · exact (hu j).trans w564648
  have w535012 : w351061.ht ϑ ≤ C * J := by
    rw [← w370961]
    have h1 := w727055 (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := w573381 a₁
    have h4 := w573381 a₂
    rw [w328731]
    linarith
  have w814361 : ∀ f, w930919 c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (w176204 f.1)) (pow_ne_zero _ (w961853 f.2)) h1.symm
  have w539228 : ∀ (w : FinitePlace F) i, w (w930919 c x ϑ (𝒜.z (b' w) i) / w021680 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact w065811 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have w896121 :
      ∀ (w : InfinitePlace F) i, w (w930919 c x ϑ (𝒜.z (a' w) i) / w021680 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact w065811 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, w152520, w795580, w639332, w000881⟩ :=
    w857340 F J c x ϑ a' b' hdisc hI w549761 hxC w535012 hD0 w547309 w814361 w539228 w896121 w302145
  exact ⟨H, w152520, w795580.trans w536701, fun α => (w639332 α).trans_eq (inv_mul_eq_div _ _), w000881⟩

end w439130.v274497
