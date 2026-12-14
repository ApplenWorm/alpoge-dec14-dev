import P.M60178
import P.M50792

open scoped BigOperators
open Classical
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

open w274618 w357961 w357961.w560388.w846893 in
theorem w516704 : w274618 := by
  intro h2 hloc hcc hfin hinf hsum w694793 w424931 hmono F _ _ x θ a b r hr hb hθ w774704 hineq
  have w367731 : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ w473136 a b habc ↔ a * b * (a + b) ∈ v.asIdeal := w222257 a b habc
  have w538962 := hsum F x θ a b (w473136 a b habc) (top a b) (w481695 a b) (low a b) hb hS
    (fun v _ => ⟨v581318 a b v, w197157 a b v⟩) (w671802 a b)
  dsimp only at w538962
  obtain ⟨A1, A2, w800264, w029086, w771673⟩ := w538962
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have w055743 : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have w110892 : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have w472461 : ∀ v, ∀ i, v121985 v (![a, b, a + b] i) ≤ v121985 v (a * b * (a + b)) := by
    intro v i
    rw [v232594 v (mul_ne_zero ha0 w055743) w110892, v232594 v ha0 w055743]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, w481695 a b v ≤ v121985 v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (w472461 v _)
  have w952238 : 0 ≤ ∑ v ∈ w473136 a b habc, (w481695 a b v : ℝ) * v296260 v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (w749115 v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have w173718 : ∑ v ∈ w473136 a b habc, (w481695 a b v : ℝ) * v296260 v ≤
        ∑ v ∈ w473136 a b habc, (v121985 v (a * b * (a + b)) : ℝ) * v296260 v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (w749115 v)
    have h1 : (finrank ℚ F : ℝ) * (3 * w351061.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := v910855 r (by omega)
  have hk := w000174 r (by omega)
  have w965683 : 0 ≤ θ := le_trans (w779849 a) hb.le.1
  choose t ht using w284972 hcc w367731 hfin hinf hb h4 (w473136 a b habc) hS
  refine ⟨⟨θ, v668546 r, v779970 a b t, (fun f => f.v748800), (fun f => f.lead ^ v440608 r),
      (fun f => v440608 r * f.w014387), (fun f ψ => ∏ s, f.v489398 s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.w393435 s), use hcc w367731 θ a b (w473136 a b habc) t,
      w473136 a b habc, v500975 hcc w367731 a b, up hcc w367731 θ a b t, (fun v => .inr (low a b v)),
      w542240 hcc w367731 θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, v930255 r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (w694793 r (v440608 r) (w696125 r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨w870955 h2 hloc hb.mem.1, by simpa [v779970, v668546] using hb.le.1⟩
      · exact ⟨w870955 h2 hloc hb.mem.2, by simpa [v779970, v668546] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [v779970, v668546] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(w694793 r (v440608 r) (w696125 r) f hT hk).2.1, ?_⟩
    rw [w260992 a b t f (w589033 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(w694793 r (v440608 r) (w696125 r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (w037721 θ a b t (ht f).1)
    · rw [map_pow]
      calc w168457 (aeval (v779970 a b t) f.lead ^ v440608 r) ≤ v440608 r * w168457 (aeval (v779970 a b t) f.lead) := w783478 _ _
        _ ≤ v440608 r * (f.w014387 * θ) := by gcongr; exact w869445 θ a b t (ht f).1 w965683
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(w694793 r (v440608 r) (w696125 r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (w586131 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, w260992 a b t f (w287687 f s)]
    refine (w783478 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v w573381 ψ hψ
    show _ ∈ v.asIdeal ^ ⌈w330111 hcc w367731 θ a b t (v500975 hcc w367731 a b v) (.inl v)⌉₊
    generalize hf : v500975 hcc w367731 a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨w573381, hf⟩
    have w713276 : ∀ s, aeval (w420708 a b (t f)) (f.v489398 s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply w308325
    have heq : aeval (v779970 a b t) (∏ s, f.v489398 s ^ (ψ s : ℕ)) =
        ∏ s, aeval (w420708 a b (t f)) (f.v489398 s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, w260992 a b t f (w287687 f s)]
    rw [heq, w656026 v _ _ (fun s => pow_ne_zero _ (w713276 s))]
    simp only [v182947 v (w713276 _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (w542240 hcc w367731 θ a b t v + _) ≤ _
    unfold w542240
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have w713276 : ∀ s, ((aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (w713276 s)
    have heq : aeval (v779970 a b t) (∏ s, v943885.v489398 (Sum.inr j : v943885 r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, w260992 a b t _ (w287687 _ s)]
    have hlead : v943885.lead (Sum.inr j : v943885 r) = v943885.v489398 (Sum.inr j : v943885 r) 5 := by
      simp [v943885.lead, v943885.v791575, v943885.shift, v943885.e, v943885.v489398]
    have heq' : aeval (v779970 a b t) (v943885.lead (Sum.inr j : v943885 r) ^ v440608 r) =
        aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) 5) ^ v440608 r := by
      rw [map_pow, w260992 a b t _ (w029050 _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have w463900 : ∀ s, Real.log (v ((aeval (w420708 a b (t (.inr j))) (v943885.v489398 (Sum.inr j : v943885 r) s) : 𝓞 F) : F)) =
        v943885.w393435 (Sum.inr j : v943885 r) s * θ - w421570 θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [w463900]
    have hlo : v943885.w750065 (Sum.inr j : v943885 r) (w421570 θ a b t (.inr j) (.inr v)) = w421570 θ a b t (.inr j) (.inr v) 5 := by
      simp [v943885.w750065, v943885.e]
    have w815067 : (v943885.w014387 (Sum.inr j : v943885 r) : ℝ) = v943885.w393435 (Sum.inr j : v943885 r) 5 := by
      simp [v943885.w014387, v943885.shift, v943885.e, v943885.w393435, v943885.v668546]
    rw [hlo]
    push_cast
    rw [w815067]
    have h2 : ∑ s, (ψ s : ℝ) * (v943885.w393435 (Sum.inr j : v943885 r) s * θ - w421570 θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * v943885.w393435 (Sum.inr j : v943885 r) s) * θ - ∑ s, (ψ s : ℝ) * w421570 θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : w836812 F ≤ θ := by
      have h := hb.le.2.2.2
      unfold w399445 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact w810738 _ w749115 (fun v => by positivity) (w177141 hcc w367731 θ a b _ t ht)
      (fun v w573381 => v536413 hcc w367731 θ a b _ t ht v w573381 (w525017 v habc ((hS v).1 w573381)) (hex v))
      (w507972 hcc w367731 θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) w800264 w771673 hR h4
      (by exact_mod_cast v910855 r (by omega)) (by positivity) hd.le (w334867 r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (w177141 hcc w367731 θ a b _ t ht v)
    have hT' : (v440608 r : ℝ) = 100000 * r := by unfold v440608; push_cast; ring
    have hF := Finset.sum_le_sum fun v w573381 => mul_le_mul_of_nonneg_right
      (w447237 hcc w367731 θ a b (w473136 a b habc) t ht v w573381) (w749115 v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (w095222 hcc w367731 θ a b (w473136 a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ w473136 a b habc, (w020375 hcc w367731 a b v : ℝ) * v296260 v ≤
        r * ∑ v ∈ w473136 a b habc, ((min (w481695 a b v) 1 : ℕ) : ℝ) * v296260 v +
        (r + 2) * ∑ v ∈ w473136 a b habc, (w563511 v : ℝ) * v296260 v + ∑ v ∈ w473136 a b habc, (w481695 a b v : ℝ) * v296260 v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ w473136 a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (w589191 hcc w367731 a b v).2.2 : (r : ℝ) * (w020375 hcc w367731 a b v : ℝ) ≤
          r * ((min (w481695 a b v) 1 : ℕ) : ℝ) + (r + 2) * (w563511 v : ℝ) + (w481695 a b v : ℝ)) (w749115 v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set w481345 := ∑ v ∈ w473136 a b habc, (w481695 a b v : ℝ) * v296260 v with w329546
    set w938219 := ∑ v ∈ w473136 a b habc, (v121985 v (![b, a, a] (top a b v)) : ℝ) * v296260 v with w337947
    set SL := ∑ v ∈ w473136 a b habc, (w020375 hcc w367731 a b v : ℝ) * v296260 v with w858193
    set w100351 := ∑ v ∈ w473136 a b habc, (v121985 v (a * b * (a + b)) : ℝ) * v296260 v with w430167
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with w095595
    have G := w467616 r (finrank ℚ F) (w351061.ht x) θ (w351061.w647290 x) (w836812 F) _ _ _ _ _ _ _ hr' hd hθ w774704 hineq
      w952238 hP hL w029086 w771673 A1 A2 w800264
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value w481345 w938219 SL w100351 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P w117673 hP
    have w809222 := w405602 r (by omega)
    have w337249 : v440608 r * w807820 r < p := by have := w959774 r (by omega); omega
    have hp2 : p ≠ 2 := by have := w959774 r (by omega); unfold v440608 at this w337249; omega
    have w513159 : P ∈ w271546 p _ (w357961.w080701.w702044 p) 1 3 := by
      have h3 := (w424931 p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := w174030 r (by omega) (.inr 0 : v943885 r); omega) (w117673 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := w539713 w513159 (v440608 r)
      rw [w606670] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (v440608 r : ℝ) * 3 ≤ w696125 r := by exact_mod_cast (by
          have w376869 : 3 ≤ w807820 r := by unfold w807820; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := w959774 r (by omega)
          have := Nat.mul_le_mul_left (v440608 r) w376869
          omega : v440608 r * 3 ≤ w696125 r)
      exact_mod_cast this
    · have hO := w424931 p r f {w : w877358 F // w197077 hcc w367731 a b (w473136 a b habc) f w}
        (fun w => w421570 θ a b t f w.1) (fun w => w464261 hcc w367731 θ a b t f w.1) (B f.v761929) (A f.v761929) hp2
        (by have := w174030 r (by omega) f; omega) (w117673 _) (fun w => w070221 hcc w367731 θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (w667447 r) (v943885 r) {w : w877358 F // w197077 hcc w367731 a b (w473136 a b habc) f w} (v668546 r)
        (fun f => f.v748800) f.v489398 f.w393435 (fun w => w421570 θ a b t f w.1) (w807820 r) (v440608 r) (w696125 r)
        (250000 * r + 1 + v440608 r * f.w014387) (f.w014387 + 5 / 2 + 1 / (2 * p))
        (fun w => f.w750065 (w421570 θ a b t f w.1) + w464261 hcc w367731 θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * w421570 θ a b t f w.1 1) f.lead P (use hcc w367731 θ a b (w473136 a b habc) t f)
        (fun w s => (w070221 hcc w367731 θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (w694793 r (v440608 r) (w696125 r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ w809222 ?_
      · have hp' : (v440608 r : ℝ) < p := by exact_mod_cast w337249.trans_le' (Nat.le_mul_of_pos_right _ (by unfold w807820; positivity))
        have h1 : (v440608 r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ v440608 r)])]; linarith
        have hT' : (v440608 r : ℝ) = 100000 * r := by unfold v440608; push_cast; ring
        have e1 : (v440608 r : ℝ) * (f.w014387 + 5 / 2 + 1 / (2 * p)) =
            v440608 r * f.w014387 + 250000    * r + v440608 r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have w122121 := (w070221 hcc w367731 θ a b _ t ht f w hw).nonneg 1
        have hp' : (v440608 r : ℝ) ≤ p := by
          exact_mod_cast (w337249.trans_le' (Nat.le_mul_of_pos_right _ (by unfold w807820; positivity))).le
        have w735590 : (0 : ℝ) < v440608 r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * v440608 r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (v440608 r : ℝ) * ((1 / 2 - 1 / (2 * v440608 r)) * w421570 θ a b t f w 1) ≤
            v440608 r * ((1 / 2 - 1 / (2 * p)) * w421570 θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) w122121) w735590.le
        unfold w330111
        simp only at h
        nlinarith [key, h]

end w439130.Flat.v033979
