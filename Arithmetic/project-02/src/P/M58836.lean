import P.M72587
import P.M28699
import P.M98542

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module

namespace w892214

variable {F : Type} [Field F] [NumberField F]

theorem w339946 : 0 ≤ w836812 F := by
  unfold w836812
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w212848 : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem w520742 (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end w892214

open w892214 w830469 in
theorem w368514 : w892214 := by
  intro w332825 w251088 w201916 w876472 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, w596599, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨w777573, w855981, -, -, -⟩ := H.small
  obtain ⟨w843004, -, -, hy'⟩ := H.flat
  have w647932 : H.Δ ≠ 0 := H.ne.1
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w579870 : (0 : ℝ) < finrank ℚ F := by linarith
  have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg w110546
  have w542852 : 0 ≤ w836812 F := w339946
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have w978814 : 40 * (1 + Real.log (finrank ℚ F)) ≤ w399445 n F := by
    unfold w399445
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have w965683 : 0 ≤ c.θ := by linarith
  have w684334 : 32 * (w168457 H.Δ + Real.log (3 * w640820 F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w156710 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have w776496 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w345050 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right w156710 w965683
  have w203211 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have w518418 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have w605702 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have w804199 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w861066 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have w076789 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := w605702 f; omega
  have hz : ∀ m : Fin 2, w168457 (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, w646646, w779513, hM3, w173450, hst⟩ := w876472 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ w647932 (hz 0) (hz 1)
    w684334 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at w173450 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := w173450 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have w165435 : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (w173450 v)
    rw [Real.log_exp, Real.log_mul w579870.ne' hpos.ne'] at h1
    linarith
  have w587115 : c.θ - 9 - Real.log (finrank ℚ F) ≤ w370835 a := by
    have hs := w013638.w455898 a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w165435 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle w579870
  have w115161 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (w520742 _ _ j).trans ?_
    have h0 := (w763970 (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (w763970 (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have w082541 : w168457 a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp w965683)
    refine (w357141 hB w115161).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) w579870.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) w647932
  obtain ⟨m, w195375, w117257⟩ := w201916 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at w195375 w117257
  have w814361 : β ≠ 0 := by
    intro h0
    apply w212848 (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have w565091 : w168457 (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := w357141 (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have w619423 : w168457 (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * w640820 F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have w747348 := w137327 (((2 : ℤ) : 𝓞 F)) H.Δ
    have w583709 : w168457 H.Δ + Real.log (3 * w640820 F) ≤ c.θ / 32 := by linarith
    have w462446 : w168457 (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + w168457 H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add w462446 hcard) le_rfl) ?_
    linarith
  have w398775 : w168457 β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := w195375.trans w619423
  have w590688 : ∀ f, w168457 (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (w117257 f).trans w619423
  have w607834 : w780992 n β := by
    have hF := w332825 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (w843004 _)).1
  have w964057 : w780992 n a := by
    have hF := w332825 (𝓞 F) n
    have w333658 := (hwl (x 0)).2.2.1
    have w922698 := (hwl (x 1)).2.2.1
    have hj1 : w780992 n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ w333658 (hF.2.1 _ _ hj1 w922698).2.2).1
  refine ⟨j, a, M, β, hj, ha0, w646646, w814361, by linarith, by linarith, by linarith [v896959.w779849 M], by linarith, ?_⟩
  intro q i hq hi1 w264240 w802658
  obtain ⟨Y', e', w153730, hU, w853905, w526117, w179044, w563661, w881007⟩ := w251088 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 w264240 w802658
  have w899368 : ∀ l, Y' (.inl l) = c.z l := fun l => (w153730 l).1
  have w769763 : ∀ l, e' (.inl l) = c.w l * i := fun l => (w153730 l).2
  set L : ℝ := Real.log q with w842274
  have w094685 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) w094685
  have w588376 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast w802658
  have w935669 : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have w257143 : c.θ ≤ i * L + L := by linarith
  have w532520 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right w156710 hL.le
  have w687085 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right w776496 hL.le
  have w042665 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left w257143 (by positivity)
  have w610599 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have w028387 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have w760769 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have w420040 : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have w004599 : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have w392257 : 2 * (h : ℝ) ≤ i := by exact_mod_cast w420040
  have w355094 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast w004599
  have w451420 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right w392257 hL.le; linarith
  have w183398 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right w355094 hL.le; linarith
  have w230379 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have w587115 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have w128625 : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have w360284 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [w587115]; linarith)).trans_eq (Real.exp_log w128625)
  obtain ⟨s, t, w393900, w298515, hNM, hls, hlt⟩ := hst _ w360284
  rw [w587115] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : w205062 ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : w205062 ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have w170323 : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have w356495 : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have w326395 : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have w910977 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have w369859 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have w280421 : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have w430807 : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have w986238 : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have w410163 : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have w368920 : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have w717726 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have w445233 : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have w292343 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      w168457 X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        w168457 X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have w066881 := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← w842274]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := w076789 f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have w354342 : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := w076789 f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [w170323]; exact w899368 l, by rw [w430807]; exact w769763 l⟩, by rw [w170323]; exact hU,
    ⟨by rw [w170323]; exact w853905, by rw [w430807]; exact w526117⟩, fun f ψ => by rw [w430807]; exact (w179044 f ψ).1, ⟨va, w986238⟩,
    ⟨w910977, by rw [w717726, hh]⟩, fun f => ⟨w280421 f, w445233 f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [w170323, w430807]
      obtain ⟨h1, h2, h3⟩ := w563661 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, w986238]
        refine ⟨w964057, by linarith, by linarith⟩
      ·
        rw [w356495, w410163]
        obtain ⟨s', hs'⟩ := w393900
        refine ⟨by rw [hs']; exact w843004 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [w326395, w368920]
        obtain ⟨t', ht'⟩ := w298515
        refine ⟨by rw [ht']; exact w843004 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [w910977, w717726]
        obtain ⟨M', hM'⟩ := w779513
        refine ⟨by rw [hM']; exact w843004 M', by linarith, by linarith⟩
      ·
        rw [w369859, eβ]
        exact ⟨w607834, w292343 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) w398775⟩
    ·
      rw [w280421, w445233]
      obtain ⟨y'', w417329⟩ := hy' f
      refine ⟨by rw [w417329, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact w843004 _,
        w292343 _ _ (hef f).1 (hef f).2 (w590688 f)⟩
  ·
    have w190203 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have w044465 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, w170323, w430807]
    have w193506 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, w170323, w430807, w899368, w769763]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [w174354]
      rw [aeval_rename, w044465]
      exact w881007 r
    ·
      simp only [w174354, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, w986238, w170323, w430807, w899368, w769763, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [w174354, map_sub, map_mul, aeval_X]
      simp only [w910977, w717726, w356495, w410163, va, w986238, w326395, w368920, w170323, w430807, w899368, w769763, hw 1, one_mul]
      rw [w787826 _ _ (show 6 * i + i = 7 * i by ring),
        w787826 _ _ (show 6 * i + i = 7 * i by ring)]
      have w462571 : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [w462571]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ w190203)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [w174354]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have w952903 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, w193506, w137723 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [w369859, eβ, w170323, w430807, (w179044 f ψ).2 hψ, (w179044 f ψ).1, w280421, w445233, min_eq_left w952903]
        rw [w787826 _ _ rfl, w787826 _ _ (w354342 f ψ)]
        push_cast
        ring
      · simp

end w439130.Flat
