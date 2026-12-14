module
public import P.M93748
public import P.M86537
public import P.M60432
public import P.M32511
public import P.M34673
public import P.M16715

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ}

theorem w785510.w184661 (hΓ : w436634 Γ) (hs : s.w026923) (hb : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Unit} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : w785510 V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((w126701^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : w767388 Γ := hΓ.1
  have hH : w767388 (w126701^[7] Γ) := hG.w812168 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := w785510.w567024 hG hs hb (fun _ : Unit => h) (Λ := h.w351979)
    (fun _ => rfl)
  obtain ⟨w632393, hdesc, hbase⟩ := hD ()
  obtain ⟨w394419, w568858, w098827⟩ := hdesc.v022012 hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := w785510.w286295 s c
  have w013210 : ∀ l, h.w931462 l ∈ h.w351979 := fun l => Or.inl ⟨l, rfl⟩
  have w703215 : ∀ v, h.w404215 v ∈ h.w351979 := fun v => Or.inr ⟨v, rfl⟩
  have h7 : w126701^[7] Γ b ≤ (w126701^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ w126701^[k] Γ b → x ≤ (w126701^[7] Γ)^[3] b :=
    fun hk hx => (hG.w775925 hx hk).trans h7
  have hbb' : b ≤ (w126701^[7] Γ)^[3] b := hH.w016201 3 b
  have w554366 : 8 * m ≤ (w126701^[7] Γ)^[3] b := hH.v904578 (show 8 ≤ (w126701^[7] Γ)^[2] b from hH.v764192 (by norm_num)) (hH.v558824 2 hmb)
  have h3 : w126701^[3] Γ ((w126701^[7] Γ)^[3] b) ≤ (w126701^[7] Γ)^[4] b := hG.w970934 (by norm_num) le_rfl
  have h5 : w126701^[5] Γ b ≤ (w126701^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.w970934 (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have w091250 : w126701^[3] Γ ((w126701^[7] Γ)^[3] b) ≤ (w126701^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have w611085 : ((w126701^[3] Γ ((w126701^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((w126701^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 w091250
  have w361069 : ((w126701^[5] Γ b : ℕ) : ℝ) * (w126701^[3] Γ ((w126701^[7] Γ)^[3] b) : ℕ) ≤ ((w126701^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.v904578 h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).w985024
  have w053404 : (0 : ℝ) < w126701^[3] Γ ((w126701^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.w812168 3).v269580 _)
  have hSK : (V.X ()).size * (w126701^[3] Γ ((w126701^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left w611085 hS).trans ((mul_comm _ _).le.trans hlt)
  have w092688 : (w126701^[5] Γ b : ℕ) * (V.X ()).size * (w126701^[3] Γ ((w126701^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right w361069 hS).trans hlt
  have hlt' := w189896.w038232 hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.v207317 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (w559672.v728609 hG hb _))
    ((w559672.w743188 hG hb h.w351979 hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) w632393
    ⟨hbase.mono (hj (by norm_num) le_rfl), w394419.mono h7, fun _ _ => w947602 _, fun _ _ => w947602 _⟩
    (fun f z hz => (w568858 f z hz).trans h7) (fun f => (w098827 f).trans h7)
    (fun v => ⟨_, w703215 v⟩) (fun w => ⟨_, w013210 w.maximalIdeal⟩)
    ((w194980.w582833 _).trans ((le_div_iff₀ w053404).2 hSK))
    (fun w z hz => by
      have := (hdesc.w867625 (w013210 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.w945808 hG hb hc (w703215 v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ w053404).2 w092688)))
  have hU := h.w222319
  have hq := h.q_pos
  rw [w651601 hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.w867625 (w013210 w.maximalIdeal)).2) (fun v => (hc' hdesc (w703215 v)).2)] at hlt'
  have w463900 : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [w463900] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have w638056 : (8 * m : ℝ) ≤ (w126701^[7] Γ)^[3] b := by exact_mod_cast w554366
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have w531709 : V.J () / ((w126701^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((w126701^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.v207317 ()]) (by linarith) w638056
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((w126701^[7] Γ)^[3] b : ℕ) = B at hlt' w531709
  linarith only [hlt', w531709, mul_le_mul_of_nonneg_right hfr hlq, h.w887930]

end w439130.w250134
