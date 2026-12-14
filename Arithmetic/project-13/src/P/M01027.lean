module

public import P.M02418
public import P.M74479

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w142066

def bound (h s L p : ℝ) (n : ℕ) (R G bs w956954 : ℝ) : ℝ :=
  (w943200.w159855 R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (w956954 ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem w761198 (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → v879065 A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).w570589 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → v879065 A} (ha' : ∀ j, (w126730 ρ a j).w671985 (a' j))
    (hY : (w482381 h (w988794 ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (w482381 h (w988794 ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((w482381 s (w988794 ρ A c') a v).ex F s)
        ((w482381 h (w988794 ρ A c) a v).ex F h) := by
  have w736210 : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (v023617 a v).ex F h h h ≤ (v717013 a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((w590455 (fun _ => v879065.w671985.v419109 _) ha' _).w222813 F hh).trans hY
    rw [w199214 _ _ _ F hc hh, w199214 _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((w903368 h a v h).w222813 F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := w943200.w767405 (Y := v023617 a v) (J := Sum.inl) (w849010 a v) hg hh hs hR
    (fun l => ((a l.1).w920438 l.2).trans (ha l.1)) hG n
  rw [w002681, hK] at key
  have e1 := w199214 s a v F hc' w736210
  have e2 := w199214 h a v F hc w736210
  rw [w930260.w100590 F (hh.trans_le hs) w736210, ← hΛ] at e1
  rw [w930260.w100590 F hh w736210, ← hΛ] at e2
  have w694113 := w943200.w196612 F (v717013 a v) h s s w736210
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have w207706 : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← w207706, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have w033666 := mul_le_mul_of_nonneg_left w694113
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination w033666 + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (v717013 a v).ex F h h G) * f2

theorem w880375 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs w956954 : S → ℝ} {w788649 w146577 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 w788649))
    (w514821 : Tendsto w956954 𝒰 (𝓝 w146577)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (w956954 σ)) 𝒰 (𝓝 (bound h s L p n 0 s w788649 w146577)) := by
  have w354342 : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have w922764 : Tendsto (fun σ => w943200.w159855 (R σ) (G σ)) 𝒰 (𝓝 (w943200.w159855 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := w514821.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((w922764.pow 2).pow _).mul
    (((w354342 _).mul (h1.add ((w354342 _).mul (w354342 _)))).add ((h2.mul (w354342 _)).const_mul 2))

theorem w752632 {h s ϱ p w788649 w146577 : ℝ} (hh : 0 < h) (hs : 0 < s) (w041845 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s w788649 w146577) : ϱ ≤ w788649 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log w041845]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have w694113 : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos w041845]; congr 1; field_simp
  have w033666 : w943200.w159855 0 s = 1 := by simp [w943200.w159855]
  simp only [bound, e1, e2, w694113, w033666, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (w146577 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem v722247 {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end w357961.v174784.w142066
