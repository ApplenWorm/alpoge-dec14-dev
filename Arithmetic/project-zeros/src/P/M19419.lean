module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M21759
public import P.M95805
public import P.M18009
public import P.M33401
public import P.M38105

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w640104

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem w859615 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    w841544 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : w889322 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧ Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : w551197 w sc q' (fun m μ => min (p α m μ) θ), w464626 ζ) →
    w974681 sc p y lo U δ →
    w974681 sc (fun α m μ => p α m μ - θ) (w145985 θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * v670591 sc 4 + 2 * v670591 sc 1) := by
  obtain ⟨c₀, hc₀⟩ := w442503
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ w971163 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w146387 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have w245098 := fun α => w759801 (c₀ := c₀) hT.1 w971163 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ w944487 hdvd w047459 w579137 w033232 w943554 w718790 using w245098
  have w781166 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [w146387 α]) (one_le_pow₀ w857782)) (w943554 α)
  have w790384 : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (w146387 α).trans (w781166 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (w944487 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := w790384 α; intro h0; rw [h0] at this; norm_num at this⟩
  set w340002 : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with w717279
  have hQb := fun α => w074436 (w790384 α) w857782 10
  have w419786 : ∀ α, (1 : ℝ) ≤ w340002 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (w790384 α) (one_le_pow₀ w857782)) (hQb α).1
  haveI : ∀ α, NeZero (w340002 α) := fun α => ⟨by have := w419786 α; intro h0; rw [h0] at this; norm_num at this⟩
  set w565278 : σ → ℕ := fun α => ⌈(w340002 α : ℝ) * sc.T ^ 10⌉₊ with w430052
  have w376242 := fun α => w074436 (w419786 α) w857782 10
  have w652099 : ∀ α, (1 : ℝ) ≤ w565278 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (w419786 α) (one_le_pow₀ w857782)) (w376242 α).1
  haveI : ∀ α, NeZero (w565278 α) := fun α => ⟨by have := w652099 α; intro h0; rw [h0] at this; norm_num at this⟩
  have w119461 : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have w071735 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (w119461 α).trans (Real.log_le_log (by linarith [w146387 α]) (w781166 α))
  have w913897 : ∀ α, (Q₀ α : ℝ) ≤ w340002 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [w790384 α]) (one_le_pow₀ w857782)) (hQb α).1
  have w574947 : ∀ α, (w340002 α : ℝ) ≤ w565278 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [w419786 α]) (one_le_pow₀ w857782)) (w376242 α).1
  have w699317 : ∀ α, lo ≤ Real.log (w340002 α) := fun α =>
    (w071735 α).trans (Real.log_le_log (by linarith [w790384 α]) (w913897 α))
  have w876623 : ∀ α, lo ≤ Real.log (w565278 α) := fun α =>
    (w699317 α).trans (Real.log_le_log (by linarith [w419786 α]) (w574947 α))
  have w831488 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have w274091 : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have w158277 : ∀ α, Real.log (w340002 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := w718790 α; push_cast at *; linarith
  have w779761 : ∀ α, Real.log (w565278 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (w376242 α).2; have := (hQb α).2; have := w718790 α; push_cast at *; linarith
  have w071167 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have w623128 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (w071167 α).trans (w781166 α)
  have w886759 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w340002 α := fun α => (w623128 α).trans (w913897 α)
  have w937475 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w565278 α := fun α => (w886759 α).trans (w574947 α)
  have e0 := hex Q₀ w623128 (fun α => ⟨w071735 α, by linarith [w718790 α]⟩)
  have w779527 := hex w340002 w886759 (fun α => ⟨w699317 α, w158277 α⟩)
  have e2 := hex w565278 w937475 (fun α => ⟨w876623 α, w779761 α⟩)
  have J₀ : ∀ α, w.w514595 sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.w514595 sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have w906491 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w718790 α]
  have w469651 : ∀ α, w623087 (w145985 θ (J₀ α).tow223076.tow889322) (J₀' α).tow223076.tow889322 (v670591 sc 4) := fun α => by
    obtain ⟨w046715, -, w417601⟩ := w985539 hT (w906491 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (w033232 α) (by push_cast; exact (hQb α).1) (by linarith [w158277 α])
      (w779527 α).1 (w779527 α).2.1 (w779527 α).2.2.1 (hcell (q' α) (w047459 α) (by linarith [w579137 α, w274091]) α)
      (Q₂ := w565278 α) (by push_cast; exact (w376242 α).1) (by linarith [w779761 α]) (e2 α).1 (e2 α).2.1
      (w779527 α).2.2.2 ⟨w046715, w417601⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have w694113 : 0 ≤ v670591 sc 4 := Real.rpow_nonneg (le_of_lt w404670) _
  have h₀ := w257263 (w920738 (h Q₀ w623128 (fun α => ⟨w071735 α, by linarith [w718790 α]⟩) J₀) θ)
    (w937819 w694113 J₀ J₀' w469651)
  have h₀' : Le w961946 (w889322.v361912 fun α => (J₀' α).tow223076.tow889322) (w145985 θ y)
      ((δ + 2 * v670591 sc 4) * √(Fintype.card σ)) := w879698 h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by linarith [w094685 α])) (w071167 α)
  refine w879698 (w975252 hT hσ (w145985 θ y) w906491 J₀' h₀' hq4 w943554 J') (le_of_eq ?_)
  ring

theorem w946291 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)))
    (h : w974681 sc p y lo U δ) :
    w974681 sc (fun α => c • p α) (w889322.smul c y) lo U (c * δ + (1 + c) * v670591 sc 1) := by
  intro Q _ hQ hQl J'
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w463900 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have J : ∀ α, w.w514595 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := w196144 (h Q hQ hQl J) c
  have h2 := w257263 h1 (w249509 c J J')
  refine w879698 h2 ?_
  have hs := w233287 hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.w126749) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * v670591 sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem w273453 {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : w889322 w (∀ α, ZMod (q α))) (h : w974681 sc p y lo U δ) : w974681 sc p (w062687 ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := v455543 (h Q hQ hQl J) (w062687 ρ φ (v665726 : w889322 w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X w611673 => ?_⟩
  have h2 := h1.2 A X w611673
  simpa [v477383.add, w889322.w883630, w062687, v477383.v665726, w903466.w305512] using h2

theorem w458549 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧
        Nonempty (w.w514595 sc (Q α) (p' α)))
    (h : w974681 sc p y lo U δ) (h' : w974681 sc p' y' lo U δ') :
    w974681 sc (p + p') (add y y') lo U (δ + δ' + v670591 sc 1) := by
  intro Q _ hQ hQl w196975
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w463900 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w319285 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.w514595 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ w319285 α).1
  have J' : ∀ α, w.w514595 sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ w319285 α).2
  have h1 := v637389 (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := w257263 h1 (w167195 J J' w196975)
  refine w879698 h2 ?_
  have hs := w233287 hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.w126749) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ v670591 sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem w402890 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    w841544 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : w889322 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧ Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : w551197 w sc q' (fun m μ => min (p α m μ) θ), w464626 ζ) →
    w974681 sc p y lo U δ →
    w974681 sc (fun α m μ => p α m μ - θ) (w145985 θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * v670591 sc 4) := by
  obtain ⟨c, hc⟩ := w859615
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have w888618 : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have w180532 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧ Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨w888618.trans (hQl α).1, (hQl α).2⟩
  have w355873 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : w551197 w sc q' (fun m μ => min (p α m μ) θ), w464626 ζ :=
    fun q' _ h1 h2 => hcell q' (w888618.trans h1) h2
  have h' : w974681 sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨w888618.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have w319285 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have w146387 : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg w146387), (hQl α).2⟩
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w306891 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt w404670) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt w404670)]; norm_num
    have w911673 : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have w428469 : 2 * v670591 sc 1 ≤ v670591 sc 4 := by
    have hsplit : v670591 sc 4 = v670591 sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold v670591
      rw [← Real.rpow_add w404670]; norm_num
    have he : 0 ≤ v670591 sc 1 := Real.rpow_nonneg (le_of_lt w404670) _
    rw [hsplit]; nlinarith
  refine w879698 (hc hT hσ hU hθ h0 w180532 y hex' w355873 h' Q hQ w319285 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end w920300.w648824
