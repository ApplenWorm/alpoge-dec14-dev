import P.M09190

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 NumberField v896959

namespace w147839

variable {F : Type} [Field F] [NumberField F]

theorem w653163 : 2 ≤ w281795 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ w836812 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp hr
  unfold w281795
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem w735406 (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem w629561 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem w500956 {x : 𝓞 F} (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold v023688
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (w629561 hx)

theorem w509958 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w370835 (a * b) = w370835 a + w370835 b := by
  unfold w370835
  rw [w500956 (mul_ne_zero ha hb), w500956 ha, w500956 hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast w629561 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast w629561 hb)

theorem w170482 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem w936728 (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835 v023688 w168457
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((w170482 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w174658 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem w212577 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : w168457 x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem w116426 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end w147839

open w147839 in
theorem w715643 (h₁ : w589692) (h₂ : w646504) : w066695 := by
  intro F _ _ u hu
  obtain ⟨v, w573381, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v w573381
  have hμ : 2 ≤ w281795 F := w653163
  have hcu : 1 ≤ Real.exp (w370835 u) := Real.one_le_exp (w735406 u)
  have w144612 : 1 ≤ Real.exp (w370835 v) := Real.one_le_exp (w735406 v)
  obtain ⟨w623420, w340323, w144738, w409406⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, w527116, -, w518073⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < w281795 F := by linarith
  have w677075 : w370835 v ≤ Real.log (3 * w281795 F) := by
    have := w409406
    rw [w509958 hu w573381, w116426 (by positivity)] at this
    linarith
  have w840865 : Real.exp (w370835 v) ≤ 3 * w281795 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * w281795 F)]
    exact Real.exp_le_exp.mpr w677075
  have w776429 : 3 * w281795 F * Real.exp (w370835 v) ≤ 9 * w281795 F ^ 2 := by nlinarith
  have w463900 : Real.log (3 * w281795 F) ≤ Real.log (9 * w281795 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero w573381 hV, w623420, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [w116426 hμ0] at w144738
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ w281795 F)
    linarith
  ·
    have h := w212577 (by nlinarith) w340323
    rw [w116426 (by positivity)] at h
    linarith [w936728 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have w211296 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * w281795 F * m := by
      intro w
      have w819670 := (hU w).1
      have w869803 := (hM w).2
      have hwu : w (u : F) ≤ m := (w881864 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at w819670 w869803
      rw [map_mul] at w819670 w869803
      have h1 : w281795 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : w281795 F * w (V : F) ≤ w281795 F * (9 * w281795 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := w212577 (by nlinarith) (w174658 w211296)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact w212577 (by nlinarith) (w527116.trans w776429)
  · exact w518073.trans (Real.log_le_log (by positivity) w776429)

end w439130.w906888.w735106.v105787

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

private lemma w772912 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : v973332 (fun _ : ι => n) → v973332 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : v174850 fun _ : ι => n) :
    v957260 p ω' (a.mapDomain e) = c * v957260 p ω a := by
  unfold v957260
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [w269440, he, hω, nsmul_eq_mul]
  ring

private lemma w201171 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem w257237 : w181620 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := w201171 _ G hd
    have h : v957260 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (w772912 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := w201171 _ G hd
    have h : γ ≤ v957260 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (w772912 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end w439130.w906888.w735106.v105787

end

end

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w784514

theorem w327845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    w385978 K n f ((w317477 p (fun _ : ι => n) K l).coeff 0) =
        (w317477 p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end w784514

theorem w130396 : w272497 := by
  intro p _ K _ ι ι' n f l
  rw [w199037, w199037, aeval_X, aeval_X, map_pow, w784514.w327845]

end w439130.w906888.w735106.v105787

end

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w730901

theorem w732962 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (w385978 K n f).toRingHom (w317477 p (fun _ : ι => n) K l) =
        w317477 p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
  split_ifs with h
  · simp only [w385978, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem v562507 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (w385978 K n f).toRingHom (WittVector.map (C : K →+* v129527 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* v129527 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, w385978]

end w730901

theorem w297168 : w384853 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, w730901.v562507]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, w730901.w732962]

end w439130.w906888.w735106.v105787

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w848554

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem w968919 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : w300491 p κ S) (G : v129527 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem w436065 (h₂ : w838964) (f : ι → ι') (e : κ → κ') (r : w300491 p κ (v129527 K fun _ : ι => n))
    (r' : w300491 p κ' (v129527 K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (w385978 K n f).toRingHom (r i))
    (G : v129527 K fun _ : κ => n) :
    w385978 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (w385978 K n e G) := by
  rw [h₂ p K (v129527 K fun _ : ι' => n) κ κ' n e r' G, w968919]
  have w795422 : (fun i => r' (e i)) = fun i => WittVector.map (w385978 K n f).toRingHom (r i) := funext hr
  rw [w795422]

end w848554

open w848554 in
theorem w738128 (h₁ : w181620) (h₂ : w838964) : w848554 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨w415612, w649543⟩ := hG
  refine ⟨w385978 K n e G, ⟨?_, ?_⟩, (w436065 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, w415612, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, w649543, rfl⟩
    rw [one_mul] at h
    have hmono : w271546 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold w271546
      exact restrictSupport_mono K fun a (ha : v957260 p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end w439130.w906888.w735106.v105787

end

end

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w491026

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem w354537 {v : v973332 dep} {k : ℕ} {a : v174850 dep} (ha : a ∈ ((X v ^ k : v129527 K dep)).support) :
    v957260 p 1 a = k * w269440 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 γ) :
    Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

def w057773 {n : ℕ} (hn : 0 < n) (l : ι) : v973332 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem w034635 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * w269440 p (w057773 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [w269440, w057773, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem w110451 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : v174850 fun _ : ι => n}
    (ha : a ∈ ((X (w057773 hn l) ^ (p ^ (n - 1) * t) : v129527 K fun _ : ι => n)).support) :
        v957260 p 1 a = t := by
  rw [w354537 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, w034635, mul_one]

theorem w936608 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (w057773 hn l) ^ p ^ (n - 1) : v129527 K fun _ : ι => n) ∈ w271546 p (fun _ : ι => n) K 1 1 := by
  refine w606670.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [w110451 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem w744804 (hn : 0 < n) (l : ν) :
    w199037 p (fun _ : ν => n) (w080701.w702044 p) (X l) = X (w057773 hn l) ^ p ^ (n - 1) := by
  simp [w199037, w317477, w057773, hn]

theorem w819014 (hn : 0 < n) (m : v608917 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (w317477 p (fun _ : ν => n) (w080701.w702044 p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (w057773 hn a) - X (w057773 hn b) * X (w057773 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, w317477, w057773, hn]

theorem w510676 {γ : ℝ} (N : ℕ) {Q : v129527 (w080701.w702044 p) fun _ : ν => n}
    (hQ : Q ∈ w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 γ) :
    (N : v129527 (w080701.w702044 p) fun _ : ν => n) * Q ∈ w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem w439203 (hn : 0 < n) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (w256465 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ w783971 p
        (w080701.w702044 p) n k' r := by
  rw [← pow_mul, w783971]
  refine ⟨X (w057773 hn i) ^ (p ^ (n - 1) * t),
      ⟨w910113.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩, ?_⟩
  · rw [w110451 hn i t ha]; exact_mod_cast ht
  · rw [w110451 hn i t ha]; exact_mod_cast w256465
  · change ev (w080701.w702044 p) (fun _ : κ => n) r (X (w057773 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end w491026

open w491026 in
theorem w547455 : w491026 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [w744804 hn a, w744804 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (w057773 hn a) - X (w057773 hn b) * X
      (w057773 hn c) := by
    rw [hr, w819014 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have w613992 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (w057773 hn a) ^ p ^ (n - 1) -
      X (w057773 hn b) ^ p ^ (n - 1) * X (w057773 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (w057773 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (w057773 hn b) ^ p ^ (n - 1) * X
          (w057773 hn c) ^ p ^ (n - 1)) := by
    rw [w613992, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have w111155 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := w936608 (p := p) (K := w080701.w702044 p) hn b
  have hc := w936608 (p := p) (K := w080701.w702044 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | w846707
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        v129527 (w080701.w702044 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine w579604 ?_ (w294710 (w510676 _ (w539713 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : v129527 (w080701.w702044 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (w439203 hn r i w846707 (k' := k') (by omega))) ?_
    refine w579604 ?_ (w294710 (w510676 _ (w539713 (w294710 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub w111155] at this ⊢
    linarith
end w439130.w906888.w735106.v105787

end
