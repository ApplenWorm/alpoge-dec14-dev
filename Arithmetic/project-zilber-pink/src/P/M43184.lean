module

public import P.M79506

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → w559729 M} {d m : ℝ} {φ w η : w250134 p M}

theorem w283555 {s : OnePoint K} {z z' : w559729 M} {ξ : w250134 p M}
    (h : dist z z' ^ 2 + w225675 ξ ^ 2 ≤ 2 * (w628217.v748064 s z' ξ - w628217.v748064 s z ξ)) (η : w250134 p M) :
    w530770 ξ η ≤ w628217.v748064 s z' η - w628217.v748064 s z η := by
  have e : √(dist z z' ^ 2 + w225675 ξ ^ 2 - 2 * (w628217.v748064 s z' ξ - w628217.v748064 s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using w628217.w457008 ξ η s z z'

theorem w142242 (h₀ : w225675 (v090231 p N z₀) = 0) (hη : η.w106031) : w628217.w943908 N z₀ η ≤ 0 := by
  have := w903466.w248048 η (v090231 p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(w518792 p N z₀).le η hη, le_abs_self (w530770 η (v090231 p N z₀))]

theorem w692847 (N : Finset (OnePoint K)) (x y : OnePoint K → w559729 M) (η : w250134 p M) :
    w628217.w943908 N x η - w628217.w943908 N y η = ∑ v ∈ N, (w628217.v748064 v (x v) η - w628217.v748064 v (y v) η) := by
  rw [w628217.w943908, w628217.w943908, Finset.sum_sub_distrib]
  ring

theorem w594163 (hw : w470615 N y m w) {v} (w573381 : v ∈ N) (z : w559729 M) :
    m ^ 2 - dist (y v) z * m ≤ w628217.v748064 v z w := by
  have := w628217.w887848 w v (y v) z
  rw [hw.con v w573381, hw.norm] at this
  linarith

theorem w282998 (hw : w470615 N y m w) {v} (w573381 : v ∈ N) (hn : w225675 (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : w250134 p M) : θ * w530770 w η ≤ w628217.v748064 v (θ • y v) η := by
  have hc := w628217.w508263 w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [w903466.w918220 _ _ ⟨θ.coe_nonneg, hθ⟩, w903466.v171606, w903466.w305512,
    Real.toNNReal_coe, w628217.w831344, hw.con v w573381, mul_zero, zero_add] at hc
  have := w283555 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (w903466.w889675 θ (y v)).trans (by rw [hn]),
      w903466.w889675, hw.norm,
      w628217.w148742, w628217.w148742, w628217.w831344]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [w903466.w126598, w628217.w831344, sub_zero] at this

structure v157942 (N : Finset (OnePoint K)) (z₀ x : OnePoint K → w559729 M) (d : ℝ) (φ : w250134 p M) :
    Prop where
  w144029 : w225675 (v090231 p N z₀) = 0
  w278090 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.w106031
  norm : w225675 φ = d
  deg : w628217.w943908 N z₀ φ = 0
  slope : ∀ v ∈ N, w628217.v748064 v (x v) φ - w628217.v748064 v (z₀ v) φ = d ^ 2

theorem w016300 (hN : 0 < N.card) (h₀ : w225675 (v090231 p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : w225675 (v090231 p N x) = N.card * d) :
    ∃ φ : w250134 p M, v157942 N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := w518792 p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • v090231 p N x with hφ
  have hn : w225675 φ = d := by rw [hφ, w903466.w889675, hS]; push_cast; field_simp
  have hx : w628217.w943908 N x φ = N.card * d ^ 2 := by
    rw [hφ, w628217.w443476, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, w628217.v748064 v (x v) φ - w628217.v748064 v (z₀ v) φ ≤ d ^ 2 := fun v w573381 => by
    have := w628217.w887848 φ v (x v) (z₀ v)
    rwa [dist_comm, hd v w573381, hn, ← sq] at this
  have e := w692847 N x z₀ φ
  have h0 := w142242 h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace v157942
variable (h : v157942 N z₀ x d φ)
include h

theorem w617739 {v} (w573381 : v ∈ N) (η : w250134 p M) :
    w530770 φ η ≤ w628217.v748064 v (x v) η - w628217.v748064 v (z₀ v) η :=
  w283555 (by rw [h.w278090 v w573381, h.norm, h.slope v w573381]; linarith) η

private theorem w457472 {z : OnePoint K → w559729 M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ w628217.v748064 v (z v) φ - w628217.v748064 v (z₀ v) φ) : v090231 p N z = (N.card * θ) • φ := by
  have H := w518792 p N z
  have hn := w903466.w603083 (v090231 p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v w573381 => (w628217.w887848 (v090231 p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v w573381).1 hn)
  have s2 := Finset.sum_le_sum fun v w573381 => (hz v w573381).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : w225675 (v090231 p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ w903466.w603083 φ), w692847 N z z₀ (v090231 p N z),
      w142242 h.w144029 H.fin]
  refine (H.v561332 (h.fin.smul _) ?_).symm
  rw [w628217.w443476, w903466.w889675, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ w628217.w943908 N z φ by
    linarith [h.deg, w692847 N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem w200999 {θ : ℝ≥0} (hθ : θ ≤ 1) :
    v090231 p N (fun v => w281695 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.w457472 fun v w573381 => ⟨?_, ?_⟩
  · have := w773463 (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.w278090 v w573381] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ w903466.w603083 φ)) two_ne_zero).1 (by linarith)
  · have := w628217.w508263 φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (w628217.v748064 v (x v) φ - w628217.v748064 v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v w573381]
    simp only at this
    linarith

theorem w329347 (hN : 0 < N.card) (hw : w470615 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * w530770 w φ + θ * d ^ 2 := by
  have H := (w518792 p N fun v => w281695 (z₀ v) (x v) θ).le w hw.fin
  rw [h.w200999 hθ, w903466.w659468, w628217.w943908, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * w628217.v748064 v (w281695 (z₀ v) (x v) θ) w := fun v w573381 => by
    have h1 := w773463 (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v w573381, hr v w573381, h.w278090 v w573381] at h1
    nlinarith [w594163 hw w573381 (w281695 (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (w281695 (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem w713211 (hN : 0 < N.card) (hw : w470615 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * w530770 w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.w329347 hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end v157942

theorem w836769 {a b : OnePoint K} (hab : a ≠ b) (u u' : w559729 M) (hη : η.w106031)
    (c : OnePoint K) : w628217.v748064 a u η + w628217.v748064 b u' η - η.v201174 ≤ w530770 (η.v892529 c) (u ⊞₂ u') := by
  have := w628217.w024730 η (w628217.w220534 _ (u ⊞₂ u')) c
  rw [w628217.w714518] at this
  linarith [w145365 p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : v157942 N (fun v => β • y v) x d φ) (hw : w470615 N y m w)
  (hy : ∀ v ∈ N, w225675 (y v) = m) (hx : ∀ v ∈ N, w225675 (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, w530770 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem w328187 {v} (w573381 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := w903466.w373261 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v w573381)

include h hy hx ht
private theorem v157942.w118731 {v} (w573381 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := w903466.v758105 (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.w278090 v w573381, w903466.w889675, w903466.w126598, hy v w573381,
    hx v w573381, ht v w573381] at this
  linarith

include hw
private theorem v157942.w072186 {v} (w573381 : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * w530770 w φ := by
  have := h.w713211 (Finset.card_pos.2 ⟨v, w573381⟩) hw hs hk (fun _ => he ▸ w328187 hy)
    fun u hu => by rw [w903466.v758105, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.w118731 hy hx ht w573381]

theorem v157942.v388482 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ w530770 (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.w072186 hw hy hx ht ha (by linarith) (by linarith) e
  have hca := w594163 hw ha (β • y a)
  rw [w328187 hy ha, e] at hca
  have h3 := w836769 hab (x a) (y b) hw.fin c
  rw [hw.v892529 hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.w617739 ha w, w903466.w044525 φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * w530770 w φ)
      (sub_pos.2 hβ')]

theorem v157942.v645221 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ w530770 (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.w072186 hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : w530770 w w = m ^ 2 := by rw [w903466.w206583, hw.norm]
  have hs := w282998 hw ha (hy a ha) hβ.le w
  have hf := w628217.w863831 w a (x a)
  rw [hww] at hs
  rw [hw.v892529 ha (hy a ha), w903466.w044525, ht a ha] at hf
  have hφw : w530770 φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.w617739 ha w])
    (by rw [w903466.w044525]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : w225675 (φ ⊞₂ β • w) ^ 2 = f := by
    rw [w903466.w909958, w903466.w889675, h.norm, hw.norm, w903466.w659468, hφw,
      h.w118731 hy hx ht ha]
    ring
  have w464243 := w903466.w828581 w φ (β • w)
  have w779645 := w903466.w828581 φ φ (β • w)
  rw [w903466.w659468, hww] at w464243
  rw [w903466.w659468, w903466.w206583, h.norm, hφw, h.w118731 hy hx ht ha] at w779645
  have w654700 : t ≤ w530770 w (φ ⊞₂ β • w) := by linarith [w903466.w044525 φ w]
  have hcon : ∀ v ∈ N, f ≤ w628217.v748064 v (x v) (φ ⊞₂ β • w) := fun v w573381 => by
    linarith [h.w617739 w573381 (φ ⊞₂ β • w), w282998 hw w573381 (hy v w573381) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left w654700 β.coe_nonneg]
  have w423081 : ∀ v ∈ N, (φ ⊞₂ β • w).v892529 v = x v := fun v w573381 => by
    have h1 := w628217.w863831 (φ ⊞₂ β • w) v (x v)
    have h2 := w903466.v758105 ((φ ⊞₂ β • w).v892529 v) (x v)
    rw [w628217.w528274, hx v w573381, hΦ, w903466.w044525] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v w573381]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, w628217.v748064 v (β • y v) w :=
    Finset.sum_le_sum fun v w573381 => hww ▸ w282998 hw w573381 (hy v w573381) hβ.le w
  have s2 : ∑ v ∈ N, w628217.v748064 v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v w573381 => by
      have := w628217.w863831 (φ ⊞₂ β • w) v (x v)
      rw [w423081 v w573381, w903466.w206583, hx v w573381] at this
      linarith [h.w617739 w573381 (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := w628217.w661804 N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [w628217.w443476, h.deg] at hD
  simp only [w628217.w943908, hw.dg] at hD
  have h3 := w836769 hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := w282998 hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [w423081 c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have w188873 : 0 ≤ ∑ v ∈ N, w628217.v748064 v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg w188873, congrArg (· * t) hk]

end Order

end w357961.w080701.w856741
