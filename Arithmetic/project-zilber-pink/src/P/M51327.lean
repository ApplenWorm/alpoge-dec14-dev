import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w231670

private theorem w201717 (hL2 : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) ∧ v089970 δ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := by
    ext i j
    simp [v886128, Matrix.mul_apply]
  obtain ⟨w006139, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact w006139⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem w010344 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  have w313712 : v886128 (1 : w467740 g).1 = 1 := by
    ext i j
    simp [v886128, Matrix.one_apply]
  rw [(hL2 g).1, w313712, ((hL2 g).2.2.1 τ).1]

private theorem w674475 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ⁻¹.1 (v089970 γ.1 τ) = τ := by
  rw [← (w201717 hL2 _ _ hτ).1, inv_mul_cancel, w010344 hL2]

private theorem w398878 (hL2 : v972529) {M : ℕ} {V : Set (w300491 g)} (hV : v556251 (w500648 M) V)
    (hinv : w059429 (w006465 g M) V = V) (γ h : w467740 g) (hh : h ∈ w006465 g M) :
    v089970 (γ * h).1 '' V = v089970 γ.1 '' V := by
  have hVs : V ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ w006465 g M, ∀ τ ∈ V, v089970 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨v089970 h.1 τ, hmem h hh τ hτ, ((w201717 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨v089970 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (w201717 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem w654305 (hL2 : v972529) (w828501 : w997614) (γ : w467740 g) {p : w300491 g} (hp : p ∈ w499241 g)
    {𝔥 : Lie g} {N : ℕ} (hA : w668408 𝔥 p) (w424745 : w457948 𝔥 p = sd p) (hD : v699124 (𝔥 : Set (v460876 g ℚ)) N) :
    ∃ w643958 : Lie g, w668408 w643958 (v089970 γ.1 p) ∧ w457948 w643958 (v089970 γ.1 p) = sd (v089970 γ.1 p) ∧ v699124 (w643958 : Set (v460876 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, w167635, w220781⟩ := w828501 g _ hα
  obtain ⟨w643958, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := w220781 𝔥 w643958 h'
  obtain ⟨-, -, hadm, -, w731127⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨w643958, hadm hA, by rw [w731127, w424745, (w167635 p hp).2.1], hden γ rfl N hD⟩

private theorem w401811 (hL2 : v972529) (w828501 : w997614) (γ : w467740 g) {p : w300491 g} (hp : p ∈ w499241 g) :
    sd (v089970 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((w828501 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem w451034 (w847376 : w973823) (w624923 : w753698) (w381279 : w502810) {𝔥 : Lie g} {N : ℕ} {v : w662671 g ℤ}
    {p q : w300491 g} (hA : w668408 𝔥 p) (w424745 : w457948 𝔥 p = sd p) (w573381 : v547096 𝔥 N v) (hq : q ∈ w499241 g)
    (hk : w746031 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : w668408 𝔥 q ∧ w457948 𝔥 q = sd q := by
  obtain ⟨w504272, hdom, hdn, hda, -⟩ := (w624923 g p).2.1 𝔥 hA
  have hnq : w496948 𝔥 q := (w381279 g 𝔥 N v p w504272 w573381 q hq).1 hk
  have w877104 : q ∈ v232593 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 w877104, ?_⟩
  rw [((w847376 g 𝔥 p w504272).2.1 q (hdom ▸ w877104)).2.2, w424745, hs]

private theorem w615601 (w624923 : w753698) (w381279 : w502810) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, v354052 c τ → w496948 𝔩 τ →
      v699124 (𝔩 : Set (v460876 g ℚ)) N → ∃ v : w662671 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : w300491 g} (hτ : v354052 c τ) {𝔥 : Lie g} {N : ℕ} (w690640 : N ≤ T)
    (hA : w668408 𝔥 τ) (hD : v699124 (𝔥 : Set (v460876 g ℚ)) N) :
    ∃ v : w662671 g ℤ, v547096 𝔥 N v ∧ w746031 (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have w504272 : w496948 𝔥 τ := ((w624923 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, w573381⟩ := hC 𝔥 τ N hτ w504272 hD
  have hp : v547096 𝔥 N v := ⟨hD.1, w573381⟩
  refine ⟨v, hp, (w381279 g 𝔥 N v τ w504272 hp τ hA.1).2 w504272, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast w690640
  have w595136 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end w231670

end w810138

theorem w810138.w231670.w178010 : w810138.v972529 → w810138.w973823 → w810138.w753698 → w810138.w997614 → w810138.w502810 → w810138.w112019 → w810138.v011509 → w810138.w321718 → w810138.w074002 → w810138.w561525 → w810138.w276988 := by
  intro hL2 w847376 w624923 w828501 w381279 w523711 hA2 w155431 w944431 w828013 g M 𝒯 c hl w001722 hc w418967 w725415 V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, w168412, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := w467740 g ⧸ w006465 g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose w632472 w660189 using fun x : Q => w725415 (v089970 (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨w176785, hCS⟩ := w523711 g c hc
  set K : ℝ := max w176785 1 with w423438
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (w632472 x) 0 with w332491
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS w484628 hcard
  have hγ : ∀ τ, ∃ γ : w467740 g, τ ∈ w499241 g → v354052 c (v089970 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ w499241 g
    · obtain ⟨γ, hγ⟩ := w418967 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose w730999 w187471 using hγ
  let cls : w300491 g → Q := fun p => (w730999 p : Q)
  have hout : ∀ p, v089970 (Quotient.out (cls p)).1 '' V = v089970 (w730999 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) (w730999 p)
    change v089970 (Quotient.out (QuotientGroup.mk (w730999 p) : Q)).1 '' V = _
    rw [hh]
    exact w231670.w398878 hL2 hV (w168412 V hV) _ _ h.2
  have w351038 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have w462571 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set w715144 := S.filter fun p => cls p = x with w268958
  have w017794 : ∀ p ∈ w715144, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have w124573 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, w668408 𝔥 (v089970 (w730999 p).1 p) ∧
      w457948 𝔥 (v089970 (w730999 p).1 p) = sd (v089970 (w730999 p).1 p) ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, w690640, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (w155431 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, w424745, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨w643958, h'⟩ := w231670.w654305 hL2 w828501 (w730999 p) hps hA w424745 hD
    exact ⟨w643958, N, w690640, h'⟩
  have w573381 : ∀ τ : w300491 g, ∃ v : w662671 g ℤ, (∃ p ∈ S, τ = v089970 (w730999 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      w668408 𝔥 τ ∧ w457948 𝔥 τ = sd τ ∧ v547096 𝔥 N v ∧ w746031 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = v089970 (w730999 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, w690640, hA, w424745, hD⟩ := w124573 p hp
      obtain ⟨v, hv1, w291978, w677075⟩ := w231670.w615601 w624923 w381279 hCS (le_max_left _ _) hK0
        (w187471 p (hVs (hS p hp).1)) w690640 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, w424745, hv1, w291978, w677075⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w393737 hvf using w573381
  set S' := w715144.image fun p => v089970 (w730999 p).1 p with hS'
  have hinj : Set.InjOn (fun p => v089970 (w730999 p).1 p) w715144 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := w017794 p hp
    obtain ⟨w569101, w255491⟩ := w017794 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q w569101).1
    have w005232 : ((w730999 p)⁻¹ * w730999 q) ∈ w006465 g M := QuotientGroup.eq.1 (hpx.trans w255491.symm)
    have hpq' : p = v089970 ((w730999 p)⁻¹ * w730999 q).1 q := by
      rw [(w231670.w201717 hL2 _ _ hqs).1, ← show v089970 (w730999 p).1 p = v089970 (w730999 q).1 q from hpq,
        w231670.w674475 hL2 _ hps]
    have := (hstab _).1 w005232 q hqs
    rw [← hpq'] at this
    exact (w484628 q w569101 p hpS this).symm
  have w438102 : S'.card = w715144.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, w636541, w903666, w551961, hw0, hrk, w619818⟩ := w660189 x (K * (T : ℝ) ^ 2) S' w393737
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := w017794 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, w187471 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [w438102]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← w462571]
      have h1 : w632472 x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (w632472 y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨w569101, w255491⟩ := w017794 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨w608490, -⟩ := w017794 q' hq'
  have hqs := hVs (hS q w569101).1
  obtain ⟨𝔥, N, hA, w424745, w424751, -, -⟩ := hvf _ ⟨q', w608490, rfl⟩
  have w532320 : w746031 ((w393737 (v089970 (w730999 q').1 q')).map (Int.cast : ℤ → ℂ)) (v089970 (w730999 q).1 q) := by
    have := (w619818 0 (Metric.mem_ball_self one_pos)).2
    rwa [w551961, hw0] at this
  have w361782 : sd (v089970 (w730999 q).1 q) = sd (v089970 (w730999 q').1 q') := by
    rw [w231670.w401811 hL2 w828501 _ hqs, w231670.w401811 hL2 w828501 _ (hVs (hS q' w608490).1), (w124573 q w569101).1,
      (w124573 q' w608490).1]
  obtain ⟨hA₁, w763031⟩ := w231670.w451034 w847376 w624923 w381279 hA w424745 w424751
    (w231670.w201717 hL2 1 (w730999 q) hqs).2 w532320 w361782
  have hA₀ : w668408 𝔥 (τ 0) := by rw [w551961]; exact hA₁
  have w370437 : w457948 𝔥 (τ 0) = sd (τ 0) := by rw [w551961]; exact w763031
  have w513829 := w944431 g M 𝒯 hl w001722 (v089970 (Quotient.out x).1 '' V) 𝔥 N (w393737 (v089970 (w730999 q').1 q')) τ w
    (hclosed _ V hV) w636541 w903666 hrk hw0 w424751 hA₀ w370437 w619818
  have hVx : v089970 (Quotient.out x).1 '' V = v089970 (w730999 q).1 '' V := by rw [← w255491]; exact hout q
  rw [w551961, hVx] at w513829
  exact ⟨q, w569101, w828013 g M 𝒯 hl (w730999 q) V q hVs hqs w513829⟩
