import P.M06571
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w576137 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.e2 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.e2 (n w187536)) w324884 := w689790
local instance (priority := 500) w399838.w930260.w105091 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w694113 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w694113 (n w187536)) w324884 := w689790
local instance (priority := 500) w399838.w930260.w888566 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w221971 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w221971 (n w187536)) w324884 := w689790
local instance w399838.w930260.w234567 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.e2 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.e2 n)) w324884 := w689790
local instance w399838.w930260.w010406 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w694113 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w694113 n)) w324884 := w689790
local instance w399838.w930260.w646598 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w221971 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w221971 n)) w324884 := w689790
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
open N.A (w656249 w109292 ev w484307 v458626 w279396 w397177 w283858)
open Module (finrank)
variable {n : ℕ} {D : w063846} {x u E w h : w295602 D.n ℝ} {P : w473129 D.n} {T : ℝ} {S : Submodule ℝ (w295602 D.n ℝ)}
theorem w005665 : w660183 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + w694113 n) + 1 + 1 := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g w357546 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := w659545 g
  have M := (w530703 D).w646030 x B.1
  have C := Z.C
  have t := B.2.1
  have w586492 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.w931005.w022064 (D := D)
  obtain ⟨_, e, b, -, O, F, -, w747348, w583709, w462446⟩ := (w530703 D).v761929 r Z.F Z.D
    (fun b => w748906 (P := P) a b ▸ fun φ _ m => w663332 (w990276.1 m φ)) B.1
  obtain ⟨st, w057762⟩ := w462446 Finset.univ (by simp)
  have R := O.w881442 M F Finset.univ
  have w507647 := F.w507647 Finset.univ
  have e1 : ∑ i, e i ∈ w103826 (w007793 P) a 1 := sum_mem fun i _ => w112414 (w747348 i).1 (w747348 i).2.2.1
  replace w583709 := w583709.1
  rw [Finset.sum_add_distrib, ← map_sum] at w583709
  generalize ∑ i, e i = E, N.A.w196953.v460018 e (v401834 D x ∘ e) Finset.univ = w at R w507647 st w057762 e1 w583709
  have w450000 : ∀ j, v401834 D x (κ j) = -κ j := fun j => w287471.1 (w357546.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.w676138 M (τ := τ) w450000 (fun j => by
    have := (w357546.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) w357546.w358304
  rw [← w357546.sum] at f1 f2
  have key : ∀ g, N.v298013 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.v584265 C Z.F Z.D ?_ e1 (Z.w095070 w586492 ?_) w583709
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.v585129 (by rw [← mulVec_smul, ← (f1 j).1, w638486 u, q]) (w357546.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [w638486 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← w794291 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, v401834 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact w936305.1 p
  have w374330 : v401834 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, w450000, Finset.sum_neg_distrib]
  have e2 : E - v401834 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have w702372 := (R.w702372 M (w484307.2 R.top)).2
    have l1 := congrArg (v401834 D x) w702372
    have w079641 := sq _ w374330
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, w702372, l1] at w079641
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • w079641
  have G := gen Z B l R w507647 st w057762
  have w504903 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [w484307, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, w962180⟩ := w426365 B.1 l t ((N.A.w079525 M R w507647).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (w484307.2 R.top))
  rw [← hδ] at w962180
  have w351761 := (w544884 (w915505 B.1)).trans (w548571 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, w283547 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (w052607 t t2 (w052607 t (w962180 j) w351761 (C.w374192 _)) (mul_nonneg (C.w374192 _) (C.w374192 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have w010739 : ∀ j, 𝐐[D, x] (w283547 (ν j)) (w283547 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := w533347 t (i := 2 * δ + 3 * n + 8) ((w962180 j).trans (w487574 t (by omega))) ((w052607 t (w052607 t t2 (w977868 t p.le le_rfl) (sq_nonneg _))
      ((R.w745872 M).trans w351761) (C.w374192 _)).trans (w487574 t (by omega)))
    have := C.w639026 (w283547 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, w857025, mul_pow, neg_sq] at this
    linarith [w533347 t d d]
  refine ⟨fun j => (Z.v585129 (f1 j).1 (w357546.pos j).1).2 fun z => (w357546.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨w013419 B.1 R Z.F Z.D st li fun j => (N.A.w023949 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (w925571 (w915505 B.1)).2 w374330⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using w357546.w692204 1, fun v => (w504903 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (w564210 _ _).trans_le ((w010739 j).trans (w487574 t (by omega)))⟩, fun α s0 u w780697 ⟨q, q0, w087246, d⟩ w991243 u4 => ?_⟩
  · rw [← sq _ (w450000 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨w283547 ⁻¹' S, fun v m => (w564210 _ _).trans_le ((s1 _ m).2.trans (w487574 t (by omega))), (N.A.w764759 w507647 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := w283547) fun v m => (s1 v m).1]
  · have w456038 := (w504903 E).1 (w484307.2 R.top)
    have w475049 := C.w545496 w374330 (w456038.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, w456038, w475049, neg_one_smul, lie_neg, neg_neg]
  replace w991243 : w093127 α *ᵥ x = x := w991243
  have a1 := key _ u.1 w991243 u4
  have a2 : ∀ v, 𝐐[D, x] (v + w093127 α *ᵥ v) (v + w093127 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := w187285 u.1 x v v
    rw [w991243] at this
    linarith [C.w639026 v (w093127 α *ᵥ v)]
  have a3 : w093127 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, w638486 u.1, ← w794291 u.1, w991243, a1]
  have w465394 : E ≠ 0 := fun z => (w357546.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have w456038 := (w357546.pos ⟨0, s0⟩).2.2.2
    have w475049 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at w475049
    replace w475049 := w475049.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (w357546.w358304 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at w456038
    rw [← sq _ (w450000 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from w456038, ← w475049, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => w465394 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (w484307.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (w675554 (c := q) ⟨q, rfl⟩ (w172850 (ν j))) (w627196 d (w172850 (ν j)))
  replace hV : w283547 V = (q : ℝ) • (w283547 (ν j) + w093127 α *ᵥ w283547 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : w283547 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (w484307.2 (by
    rw [← mulVec_smul, ← w484307.1 (nm j), w638486 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.w023949 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = w283547 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show w283547 V - _ = (q : ℝ) • (z + w093127 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, w857025]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.w374192 x)) (sq_nonneg (q : ℝ))])
  refine ⟨w013419 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 w465394
    ((congrArg w283547 z).trans (map_zero (w059000 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show w093127 α *ᵥ w283547 V = w283547 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← w083786, w780697, show w093127 1 = 1 from w261683, one_mulVec, add_comm]
  have w490815 : w283547 V ∈ w103826 (w007793 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.w990507 M R w507647).2 0 z).1
    ((N.A.w549006 M R w507647).2 (st z k)) _ (N.A.w803856 (by norm_num) (w484307.1 v1)))
  have w269817 := w807418 Z w490815 fun i k => (Z.w938749 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (w283547 V) (w283547 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, w857025]
    exact (w052607 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 w087246) 2) ((a2 _).trans (w052607 t (i := 2) (by linarith) (w010739 j) (C.w374192 _)))
      (C.w374192 _)).trans (w487574 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at w269817
  refine le_trans ?_ (w269817.trans v6)
  rw [w564210]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((w130284 ((w530703 D).mem _ _ B.1)).w374192 _)
end w581521.w926680.U
