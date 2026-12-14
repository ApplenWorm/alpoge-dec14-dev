module
public import P.M93748
public import P.M96601
public import P.M48850
public import P.M46406

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {ψ φ : Type}

theorem w433795.w993628.w184661 [Finite ψ] [Finite φ] (hΓ : w436634 Γ) (hs : s.w026923)
    (hb : s.w841495 b) (hd : d ≤ b) {V : w084521 hT s d Unit} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : w695717 s ψ φ} (hc : c.w841495 b)
    (hp : c.power = s.w441915) (hl : ∀ i, c.lines i = w433795.w467293 (c.w123202 i))
    (F : (V.C ()).w993628 c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((w126701^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := w126701^[7] Γ with w736681
  have hG : w767388 Γ := hΓ.1
  have hH : w767388 H := hG.w812168 7
  set b' := H^[5] b with w364075
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.w844162 hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨w632393, w841431, hbase, w286148, w992519⟩ := ht ()
  have w513829 := V.v207317 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have w517688 : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.v022012 hB w517688
  obtain ⟨w394419, w986900, w098827⟩ := w841431.v022012 hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have w911673 : w126701^[6] Γ b ≤ H b := hG.w375972 6 1 b
  have w974735 : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have w917417 : b ≤ b' := hH.v558824 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.w236986
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.v904578 (hH.v904578 (hH.v764192 (i := 1) (by norm_num))
      (hH.v796781 (hH.v904578 (hH.v764192 (i := 0) (by norm_num)) (hH.v558824 2 hg)))) (hH.v558824 4 hmb)
  have w300777 : w126701^[3] Γ b' ≤ H^[6] b := hG.w970934 (l := 7) (by norm_num) le_rfl
  have hA : H b * w126701^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.v904578 (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) w300777) (by norm_num)
  have w521883 : w126701^[3] Γ b' ≤ H^[100] b := hH.up w300777 (by norm_num)
  have hSB : s.w894684 ≤ (H b : ℕ) :=
    (w119141.w841495.w693291 hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.w775925 (k := 1) (hG.w033403 (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← w736681] at w394419 w986900 w098827
  clear_value b' H
  by_contra hlt
  have w619423 : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).w985024
  have hpos : (0 : ℝ) < (w126701^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.w812168 3).v269580 b').trans_le' (Nat.zero_le _)
  have w180920 : ((H b : ℕ) : ℝ) * (w126701^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have w092263 : ((w126701^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast w521883
  have hD : (V.X ()).size ≤ V.J () / (w126701^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (w126701^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right w092263 (by linarith)
      _ ≤ V.J () := w619423
  have w954584 : ((H b : ℕ) : ℝ) ≤ V.J () / (w126701^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact w180920.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans w619423)
  have w538962 := w577912.w038232 hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans w917417) w513829
    (hb.mono w917417) (hψ.trans w917417) (hφ.trans w917417) (hc.mono w917417) w632393
    ⟨hbase.mono (w974735 w911673), w394419.mono (w974735 le_rfl), fun p => (w286148 p).mono (w974735 w911673),
      fun _ _ _ => w947602 _, fun _ _ _ => w947602 _⟩
    (by rintro (p | f) z hz
        · exact w974735 (w911673.trans' (w992519 p z hz))
        · exact w974735 (w986900 f z hz))
    (fun f => w974735 (w098827 f))
    (fun v => .inr (F.w455634 v)) (fun w => F.w375968 w.maximalIdeal)
    ((V.X ()).w582833.trans hD)
    (fun w z hz => by
      have := w841431.w791521 F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (w841431.w431518 F hl (V.reduced ()) v z hz).trans
      (hSB.trans (w954584.trans (by linarith [Real.add_one_le_exp (V.J () / (w126701^[3] Γ b' : ℕ))]))))
  rw [w841431.w875112 F] at w538962
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have w941018 : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have w110546 : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have w169087 := F.w464261
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := w169087.trans' (div_nonneg hB (by positivity))
  have w531709 : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) w941018
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((w169087.trans (le_mul_of_one_le_left hL w110546)).trans_lt (w538962.trans_le w531709))

end w439130.w250134
