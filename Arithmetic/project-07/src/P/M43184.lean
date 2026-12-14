module

public import P.M79506

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → w559729 M} {d m : ℝ} {φ w η : w250134 p M}

theorem w283555 {s : OnePoint K} {z z' : w559729 M} {ξ : w250134 p M}
    (h : dist z z' ^ 2 + w225675 ξ ^ 2 ≤ 2 * (w628217.v748064 s z' ξ - w628217.v748064 s z ξ)) (η : w250134 p M) :
    w530770 ξ η ≤ w628217.v748064 s z' η - w628217.v748064 s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using w628217.w457008 ξ η s z z'

theorem w142242 (h₀ : w225675 (v090231 p N z₀) = 0) (hη : η.w106031) : w628217.w943908 N z₀ η ≤ 0 := by
  simpa [w196176.1 h₀] using (w518792 p N z₀).le η hη

theorem w692847 (N : Finset (OnePoint K)) (x y : OnePoint K → w559729 M) (η : w250134 p M) :
    w628217.w943908 N x η - w628217.w943908 N y η = ∑ v ∈ N, (w628217.v748064 v (x v) η - w628217.v748064 v (y v) η) := by
  rw [Finset.sum_sub_distrib, w628217.w943908, w628217.w943908]
  ring

theorem w594163 (hw : w470615 N y m w) {v} (w573381 : v ∈ N) (z : w559729 M) :
    m ^ 2 - dist (y v) z * m ≤ w628217.v748064 v z w := by
  have := w628217.w887848 w v (y v) z
  rw [hw.con v w573381, hw.norm] at this
  linarith
theorem w282998 (hw : w470615 N y m w) {v} (w573381 : v ∈ N) (hn : w225675 (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : w250134 p M) : θ * w530770 w η ≤ w628217.v748064 v (θ • y v) η := by
  have w425588 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := w373261 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← w225675, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ w594163 hw w573381 (θ • y v)) θ.coe_nonneg
  have h₂ := w283555 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← w225675, w889675, w889675, hn, hw.norm, w628217.w831344, w628217.w148742]
    nlinarith) η
  rwa [w126598, w628217.w831344, sub_zero] at h₂

structure v157942 (N : Finset (OnePoint K)) (z₀ x : OnePoint K → w559729 M) (d : ℝ) (φ : w250134 p M) : Prop where
  w144029 : w225675 (v090231 p N z₀) = 0
  w278090 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.w106031
  norm : w225675 φ = d
  deg : w628217.w943908 N z₀ φ = 0
  slope : ∀ v ∈ N, w628217.v748064 v (x v) φ - w628217.v748064 v (z₀ v) φ = d ^ 2

theorem w016300 (hN : 0 < N.card) (h₀ : w225675 (v090231 p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : w225675 (v090231 p N x) = N.card * d) : ∃ φ : w250134 p M, v157942 N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := w518792 p N x
  set φ := (N.card : ℝ≥0)⁻¹ • v090231 p N x with hφ
  have fin : φ.w106031 := H.fin.smul _
  have norm : w225675 φ = d := by
    rw [hφ, w889675, hS]
    push_cast
    field_simp
  have top : w628217.w943908 N x φ = N.card * d ^ 2 := by
    rw [hφ, w628217.w443476, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, w628217.v748064 v (x v) φ - w628217.v748064 v (z₀ v) φ ≤ d ^ 2 := fun v w573381 => by
    simpa only [dist_comm (x v), hd v w573381, norm, ← pow_two] using w628217.w887848 φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := w142242 h₀ fin
  have diff := w692847 N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace v157942
variable (h : v157942 N z₀ x d φ)
include h

theorem w617739 {v} (w573381 : v ∈ N) (η : w250134 p M) : w530770 φ η ≤ w628217.v748064 v (x v) η - w628217.v748064 v (z₀ v) η :=
  w283555 (by rw [h.w278090 v w573381, h.norm, h.slope v w573381, two_mul]) η

theorem w200999 {θ : ℝ≥0} (hθ : θ ≤ 1) : v090231 p N (fun v => w281695 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := w518792 p N fun v => w281695 (z₀ v) (x v) θ
  have norm := H.v591684 (w518792 p N z₀)
  rw [w196176.1 h.w144029, ← w225675, Finset.sum_congr rfl (g := fun _ => θ * d) fun v w573381 => by
    rw [dist_comm, w525881 _ _ mem, h.w278090 v w573381], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := w692847 N (fun v => w281695 (z₀ v) (x v) θ) z₀ φ
  have w476332 := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => w628217.v748064 v (w281695 (z₀ v) (x v) θ) φ - w628217.v748064 v (z₀ v) φ) fun v w573381 => by
      have := w628217.w508263 φ v (z₀ v) (x v) θ mem
      rw [← h.slope v w573381]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at w476332
  refine (H.v561332 (h.fin.smul _) ?_).symm
  rw [w628217.w443476, w889675, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left w476332 (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (w603083 _) norm 2
  nlinarith

theorem w329347 (hN : 0 < N.card) (hw : w470615 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * w530770 w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (w518792 p N fun v => w281695 (z₀ v) (x v) θ).le w hw.fin
  rw [h.w200999 hθ, w659468, w628217.w943908, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * w628217.v748064 v (w281695 (z₀ v) (x v) θ) w) fun v w573381 => by
      have h₁ := mul_le_mul_of_nonneg_left (w594163 hw w573381 (w281695 (z₀ v) (x v) θ)) hα.le
      have h₂ := w773463 (z₀ v) (x v) (y v) mem
      rw [hy v w573381, hr v w573381, h.w278090 v w573381] at h₂
      nlinarith [sq_nonneg (dist (y v) (w281695 (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem w713211 (hN : 0 < N.card) (hw : w470615 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * w530770 w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * w530770 w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * w530770 w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.w329347 hN hw hα hk hy hr hθ.1 hθ.2
end v157942

theorem w836769 {a b : OnePoint K} (hab : a ≠ b) (u u' : w559729 M) (hη : η.w106031) (c : OnePoint K) :
    w628217.v748064 a u η + w628217.v748064 b u' η - η.v201174 ≤ w530770 (η.v892529 c) (u ⊞₂ u') := by
  simpa only [w628217.w714518] using (w145365 p hab u u' hη).trans (w628217.w024730 η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : v157942 N (fun v => β • y v) x d φ) (hw : w470615 N y m w)
  (hy : ∀ v ∈ N, w225675 (y v) = m) (hx : ∀ v ∈ N, w225675 (x v) ^ 2 = f) (ht : ∀ v ∈ N, w530770 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem w328187 {v} (w573381 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := w373261 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← w225675, hy v w573381] at this
include h hy hx ht
private theorem v157942.w118731 {v} (w573381 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.w278090 v w573381, v758105, w889675, w126598, hy v w573381, hx v w573381, ht v w573381]
  ring
include hw
private theorem v157942.w072186 {v} (w573381 : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * w530770 w φ := by
  have h₁ := h.w713211 (Finset.card_pos.2 ⟨v, w573381⟩) hw hα hk (fun v w573381 => w328187 hy w573381) (r := m ^ 2 + f - 2 * t)
    fun v w573381 => by rw [v758105, hy v w573381, hx v w573381, ht v w573381]
  rw [sq_abs, h.w118731 hy hx ht w573381] at h₁
  linarith

theorem v157942.v388482 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ w530770 (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.w072186 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have w453232 : β * m ^ 2 - t ≤ w530770 w φ := le_of_mul_le_mul_left (by linarith) pos
  have w077875 := w594163 hw ha (β • y a)
  rw [w328187 hy ha, abs] at w077875
  have w617739 := h.w617739 ha w
  have two := w836769 hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.v892529 hc (hy c hc)] at two
  rw [w044525] at w617739
  linarith

theorem v157942.v645221 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ w530770 (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have w077875 : ∀ v ∈ N, β * m ^ 2 ≤ w628217.v748064 v (β • y v) w := fun v w573381 => by
    simpa only [w206583, hw.norm] using w282998 hw w573381 (hy v w573381) hβ.le w
  have prod : w530770 w φ = t - β * m ^ 2 := by
    have low := h.w072186 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.w617739 ha w
    have fib := w628217.w863831 w a (x a)
    rw [hw.v892529 ha (hy a ha), w044525, ht a ha] at fib
    rw [w044525] at up
    exact le_antisymm (by linarith [w077875 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.w118731 hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.w106031 := h.fin.box (hw.fin.smul β)
  have norm : w225675 Φ ^ 2 = f := by
    rw [w909958, w889675, w659468, w044525, prod, h.norm, hw.norm, sq]
    ring
  have w426113 : t ≤ w530770 w Φ := by
    have := w828581 w φ (β • w)
    rw [w659468, w206583, hw.norm] at this
    linarith
  have w014928 : f - β * t ≤ w530770 φ Φ := by
    have := w828581 φ φ (β • w)
    rw [w659468, w206583, h.norm, w044525 φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * w530770 (x v) (Φ.v892529 v) = 2 * f - dist (x v) (Φ.v892529 v) ^ 2 := fun v w573381 => by
    rw [v758105, w628217.w528274, norm, hx v w573381]
    ring
  have low : ∀ v ∈ N, f ≤ w628217.v748064 v (x v) Φ := fun v w573381 => by
    linarith [h.w617739 w573381 Φ, w282998 hw w573381 (hy v w573381) hβ.le Φ, mul_le_mul_of_nonneg_left w426113 β.coe_nonneg]
  have fib : Φ.v892529 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, w628217.w863831 Φ c (x c)]
  have dg : Φ.v201174 ≤ 2 * t := by
    have h₁ := w628217.w661804 N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum w077875
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => w628217.v748064 v (β • y v) Φ) (g := fun _ => β * t) fun v w573381 => by
      linarith [h.w617739 w573381 Φ, le v w573381, w628217.w863831 Φ v (x v), sq_nonneg (dist (x v) (Φ.v892529 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, w628217.w443476, w628217.w943908, w628217.w943908, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := w282998 hw ha (hy a ha) le_rfl Φ
  have two := w836769 hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end w357961.w080701.w856741
