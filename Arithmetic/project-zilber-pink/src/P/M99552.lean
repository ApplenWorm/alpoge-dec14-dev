module

public import P.M53389
public import P.M69870
public import P.M42384
import P.M10330
import P.M54430
import P.M87313
import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w691244
open w357961 w357961.w080701 w903466 w904492

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

private theorem w635078 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    w837720 K t i l = (t i l : K) := by
  simp [w837720]

private def w074574 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def w671768 (w : w178017) {k : ℕ} (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)
    (hg : ∀ v, D.g v = w320320 (c v)) (hfin : ∀ v, w.A.w152852 (D.z v)) : v746865.w494126 w.A k where
  tov999155 := D
  w858857 v := w074574 (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [w635078]
    fin_cases i <;> fin_cases l <;> simp [w074574, w320320]
  one v := by simp [w074574, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [w074574]

private theorem w401700 (w : w178017) {ω : v052466} {k : ℕ} (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)
    (hg : ∀ v, D.g v = w320320 (c v)) (hfin : ∀ v, w.A.w152852 (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * w250505 w.d (w671768 w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have w110641 : 500 ≤ X := by rw [hX]; nlinarith only [w532320, hS]
  have w035229 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have w018205 : T ≤ X := by
    have := w035229 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, w532320, hT]
  have w012985 : (k : ℝ) ≤ X := by
    have := w035229 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have w835017 : (0 : ℝ) ≤ (D.w492462 : ℝ) := Nat.cast_nonneg _
  have w181890 : (D.w492462 : ℝ) ≤ X := by
    have h1 : (D.w492462 : ℝ) ≤ k * R := by
      unfold w904492.v999155.w492462
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (w035229 R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have w404943 : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.w285291 (hfin v)
  have w886503 : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (w035229 B hB0 (by linarith only [hR1, hT]))
  have w119855 : (1 : ℝ) ≤ ((w671768 w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (w671768 w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have w014067 : ((w671768 w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (w463900 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have w700731 : Real.log ((w671768 w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [w119855]) w014067
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    linarith only [h1, h2, h3, w012985]
  have w859586 : Real.log (2 * ((w671768 w c D hg hfin).H : ℝ) * (D.w492462 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [w119855])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, w700731, w181890, w110641]
  have hE : w250505 w.d (w671768 w c D hg hfin) = 2 * (D.w492462 : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.w492462 : ℝ) ^ 2 * Real.log (2 * ((w671768 w c D hg hfin).H : ℝ) * (D.w492462 : ℝ))) := rfl
  have w966046 : 0 ≤ X := by linarith only [w110641]
  have hA : (D.w492462 : ℝ) ^ 2 * Real.log (2 * ((w671768 w c D hg hfin).H : ℝ) * (D.w492462 : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left w859586 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w835017 w181890 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.w492462 : ℝ) ^ 2 *
      Real.log (2 * ((w671768 w c D hg hfin).H : ℝ) * (D.w492462 : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, w886503]
  have hB1 : w250505 w.d (w671768 w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.w492462 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.w492462 : ℝ) ≤ 2 * X by linarith only [w181890])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have w394813 : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [w110641]
    have w429335 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, w429335, h5]
  have w568274 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
  rw [div_le_iff₀ ω.w077387]
  linarith only [hB1, w394813, w568274, hΛ]

theorem w182832 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    (k : ℝ) ^ 2 * w808611 n b - 2 * k * w217650 n (b none) (b (some (.inr j))) -
        (w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * w139207 * T + 10 * w139207 ^ 2 * T + 1) ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  classical
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w951818 := ω.w077387
  have hB0 : 0 ≤ B := le_trans (w.d.w285291 (hfin ⟨0, by omega⟩)) (hD _)
  set E := w671768 w c D hg hfin with w730890
  have w647923 : 2 * w250505 w.d E / ω.Λ ≤ 1 / 4 :=
    w401700 w c D hg hfin hT hk (by nlinarith only [w065041]) hB0 hR hD w463900 hΛ
  have w937145 : ω.w953472 (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
        dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.w600634 _ _ _ fun v _ => w833458 v
  have w531659 : ε + ∑ _v : Fin k, ε + 2 * w250505 w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, w647923, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, w647923, h0]
  obtain ⟨P, w572634, ⟨hinj, w580464⟩, w071020⟩ :=
    v052466.w953472.exists ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω w968356 w937145)
      (w232938 w.w727006 ω E).2) w531659
  have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P w572634
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨w730869, w515585⟩ := w058702 P w572634
  have w446405 : 0 ≤ e₁ :=
    le_trans dist_nonneg (w580464 ⟨0, by omega⟩ (Finset.mem_univ _) w730869 w515585)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w690713
  have w376249 : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have w874566 : N'.card = k := by
    rw [w690713, Finset.card_image_of_injective _ w376249]
    simp
  have w173605 := w159446 (w.sys P w134757) j b N' w.w012600 (by linarith only [hT]) (hn P w572634) hcard hb w536209
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (w884369 P w572634)⟩) hint
    (by simp [w690713]) (by rw [w874566]; exact hk) (by rw [w874566]; exact w328243) hlo hlh hhi w730869 w515585.1
  obtain ⟨hcong, hnorm, w459568, -⟩ := w173605
  set x := w839212 (w.sys P w134757) n b w730869 none (some (.inr j)) with w099048
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (w637941 P) := w357961.w080701.v343061 (P : ℕ)
  let nd : Fin k → OnePoint (w637941 P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp w376249
  have w908846 : ∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, w357961.w080701.v343061, w377981, w904492.v749107, w730890, w671768, w074574]
  let z : OnePoint (w637941 P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.w420401 P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.w420401 P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [w690713, Finset.map_eq_image, Finset.image_image]
    rfl
  have w627932 := w071020 nd hnd w908846 z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at w627932
  let zc : OnePoint (w637941 P) → (w.core P).W'.M.F := fun t => w072395 x (Function.invFun ρ t)
  let z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun t => (w.core P).v133105 (zc t)
  have w101838 : ∀ v, z' (nd v) = (w.core P).v133105 (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).v133105 (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have w980400 : ∀ v, z' (nd v) =
      w.v896483 P n b (w026286 w730869 none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [w101838, w178017.w220655 w P w134757]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have w354103 : 0 ≤ w139207 := by linarith only [w342570]
  have w404670 : 0 ≤ T := by linarith only [hT]
  have hx0 : w225675 (x 0) ≤ w139207 * T := by
    have hF : (fun o α => w026286 w730869 none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => w730869 α o := by
      funext o α
      simp [w026286]
    have h1 := Cone.w555798 (w.sys P w134757) hb (ϱ := w139207.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le w354103).2 (w536209 α 0 μ)) w515585.1
    have w961844 : x 0 = Cone.v896483 (w.sys P w134757) n b fun o α => w730869 α o := by
      rw [w099048, w839212, hF]
    rw [w961844]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ w354103]
    refine mul_le_mul_of_nonneg_left ?_ w354103
    have w011886 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P w572634) w011886 w404670
      _ = T := Real.sqrt_mul_self w404670
  have hxs : ∀ s, w225675 (x s) ≤ w139207 * T := by
    intro s
    have e : w225675 (x s) = w225675 (x 0) :=
      (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have w626808 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ k * (w139207 * T) := by
    have h1 := w228926 (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [w686456] at h1
    calc w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) = dist (w926984 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, w139207 * T := Finset.sum_le_sum fun v _ => by
          rw [w101838]
          show w225675 _ ≤ _
          rw [((w.core P).w870966 (x (c v)) 0).2]
          exact hxs _
      _ = k * (w139207 * T) := by simp
  have hdist : dist (w926984 (P : ℕ) (N'.map ρ) z s0) (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := w228926 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, w980400 v]
          exact w580464 v (Finset.mem_univ _) w730869 w515585
      _ = k * e₁ := by simp
  have w187101 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) = w225675 (w357961.w080701.v812354 (P : ℕ) N' (w072395 x) OnePoint.infty) := by
    have hhom : w926984 (P : ℕ) (N'.map ρ) z' s0 = (w.core P).v133105 (w926984 (P : ℕ) (N'.map ρ) zc s0) :=
      w761758 (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).w553964 Unit)
    rw [hhom, ((w.core P).w870966 _ 0).2]
    rfl
  have w045394 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (w884369 P w572634)⟩
  have w790653 := (w823429 (p := (P : ℕ)) w.w012600 b hb w045394).1
  have w707638 := w564821 (p := (P : ℕ)) w.w012600 (b none) (b (some (.inr j))) (hb _) (hb _)
    (w045394 none) (w045394 _)
  have w032394 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold w400455 w176568
    positivity
  have hL : (k : ℝ) ^ 2 * w808611 n b - 2 * k * w217650 n (b none) (b (some (.inr j))) ≤
      w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := w459568 OnePoint.infty
    rw [w874566, w790653, w707638, ← w187101] at h
    exact h
  have w177318 : w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2 + 1 := w627932
  have w029106 : 0 ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) := w603083 _
  have ha0 : 0 ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) := w603083 _
  have w741467 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (w926984 (P : ℕ) (N'.map ρ) z' s0) (w926984 (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) = dist (w926984 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) = dist (w926984 (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (w926984 (P : ℕ) (N'.map ρ) z' s0) (w926984 (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have w759457 : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) w446405
  have hsq : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [w741467]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (w225675 (w926984 (P : ℕ) (N'.map ρ) z s0))]
  have w818823 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (w139207 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right w626808 w759457
  have hpos : 0 ≤ (k : ℝ) ^ 2 * w139207 * T * (98 * e₁ + 300) := by positivity
  have w056908 : 0 ≤ w139207 ^ 2 * T := by positivity
  linarith only [hL, hsq, w818823, w177318, w032394, hpos, w056908]

end w883580.w691244
