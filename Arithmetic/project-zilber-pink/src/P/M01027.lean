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

theorem w761198 (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → v879065 A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).w570589 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → v879065 A} (ha' : ∀ j, (w126730 ρ a j).w671985 (a' j))
    (hY : (w482381 h (w988794 ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (w482381 h (w988794 ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((w482381 s (w988794 ρ A c') a v).ex F s)
        ((w482381 h (w988794 ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have w736210 : 0 < G := by nlinarith [Real.pi_pos]
  have w573381 : ∀ t, 0 < t → (v717013 a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (w482381 t (w988794 ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [w199214 t a v F rfl ht, le_antisymm (w943200.w196612 F _ h t t w736210)
      (w943200.w196612 F _ t h t w736210)]
    simp only [w943200.ex]
    rw [w930260.w100590 F ht w736210, Real.mul_rpow (Real.exp_pos _).le (w930260.w068577 _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (v023617 a v).ex F h h h ≤ ((v023617 a v).v121055 .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have w399631 := (w590455 (s := h) (b := w988794 ρ A 0) (fun k => v879065.w671985.v419109 _) ha'
      (Matrix.fromCols v 1)).w222813 F hh
    rw [w199214 h _ _ F rfl hh, w199214 h _ _ F rfl hh] at w399631 hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((w903368 h a v h).w222813 F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact w399631.trans hY
  have st := w943200.w767405 (w849010 a v) hg hh hs hR
    (fun l => ((a l.1).w920438 l.2).trans (ha l.1)) hG n
  rw [w002681, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    w573381 s hs0, w573381 h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem w880375 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs w956954 : S → ℝ} {w788649 w146577 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 w788649)) (w514821 : Tendsto w956954 𝒰 (𝓝 w146577)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (w956954 σ)) 𝒰
      (𝓝 (bound h s L p n 0 s w788649 w146577)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((w514821.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem w752632 {h s ϱ p w788649 w146577 : ℝ} (hh : 0 < h) (hs : 0 < s) (w041845 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s w788649 w146577) : ϱ ≤ w788649 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (w146577 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, w943200.w159855, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k w041845,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem v722247 {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end w357961.v174784.w142066
