import P.M83763
import P.M18622
import P.M91764
import P.M58583
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}

theorem w651982 (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.w441847.1
theorem w686566 (j : Bool) (A B : w300491 (g + r)) : (w228578 A B).submatrix (w899098 j) (w899098 j) = cond j B A := by
  ext a b; cases j <;> simp [w228578, w899098]
theorem w077701 (j : Bool) (v : w541248 (w354531 g r)) :
    AnalyticAt ℂ (fun v : w541248 (w354531 g r) => (fun a b => w210497 j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [w210497, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w468798.w612121 (w354531 g r) => ℂ) _).analyticAt v
theorem w666145 (w747348 : w971503) (j : Bool) {v : w541248 (w354531 g r)} (h : w210497 j v ∈ w982834 g r) (y : w613553 (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => v956908 (w210497 j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => v956908 (Matrix.of T') y)
    (f := fun v a b => w210497 j v a b) (((w747348 g r).1 _ h).2.2.1 y) (w077701 j v)
theorem w264425 (w747348 : w971503) (j : Bool) {v : w541248 (w354531 g r)} (h : w210497 j v ∈ w982834 g r) {c₀ : w529675 g M}
    (h0 : w228282.co M (w210497 j v) (none, c₀) ≠ 0) (L : ℕ) (a : v574918 (g + r)) : AnalyticAt ℂ (fun v => w204465 L c₀ (w210497 j v) a) v :=
  (w666145 w747348 j h _).div (w666145 w747348 j h _) h0
theorem w906692 {L : ℕ} {a : v574918 (g + r)} (h : w720778 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : v821038 o j = 0 ∨ v821038 o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [v821038, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem w584219 {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : w611616 g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : w642718 g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (w247873 g r M)) (f : w247873 g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← w250134.w427006 φ s fun c _ => hξ (f c), ← w250134.v939105 φ (hξ _) (prod_mem fun c _ => hξ _), e, w250134.v511997]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, w250134.v701206 φ (hξ _) (hξ _)], fun c => by
      simp only [← w250134.v701206 φ (hξ _) (hξ _), ← w250134.v939105 φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [w911673 c hc, w250134.v767216],
      fun c hc => ⟨by simp only [← w250134.v855644 φ (hξ _), ← w250134.v939105 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← w250134.v939105 φ (hξ _) (hξ _), (h7 c hc).2, w250134.v511997]⟩, w376869⟩
theorem w190973 {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine w810138.w527224.R.w841299 (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : w611616 g r M m} {c₀ : w529675 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {w275744 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (w467740 (w354531 g r))}
  {ρ : Bool → Γ →* w467740 (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : w642718 g r M} {S : Fin m → ℂ} {ev : w377109 T →+* ℂ}
theorem w418002 (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : w210497 j p.2.1 ∈ w982834 g r ∧
    w228282.co M (w210497 j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.v343061 (w228282.co M) (none, c₀) (w210497 j p.2.1) k := by
  obtain ⟨a1, a2, a3, w560602, -, w142267⟩ := (C.w715738 p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (w142267 c).1⟩, ⟨a2, w560602, fun c => (w142267 c).2⟩]
theorem w023782 (w266215 : w468798.w490032) (w222759 : w363719) (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    w210497 j (w468274 γ.1 p.2).1 = v089970 (ρ j γ).1 (w210497 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (w222759 g r g r).2.1 _ _ ((C.w321856.grp γ).2.2 false) ((C.w321856.grp γ).2.2 true)
  have h1 := ((w266215 _ p.2.1).2 γ.1 ((C.w321856.w511153.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (w418002 C false hp).1 _ (w418002 C true hp).1
  rw [← (C.w321856.w683382 p hp).2, e, ← (C.w321856.grp γ).1, ← h1] at h2
  change (sym (w177209 γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, w686566]; cases j <;> rfl
theorem w014189 (w266215 : w468798.w490032) (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    w468274 (x * a).1 p.2 = w468274 x.1 (w468274 a.1 p.2) :=
  Prod.ext ((((w266215 _ p.2.1).2 a.1 ((C.w321856.w511153.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem w825271 (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.w321856.w511153.mem p hp).1 (by simp [w965520, v132272, e])
theorem w549791 (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (j : Bool) (γ : Γ) : w217070 4 (w769232 (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem w054908 (D : w063846 I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ w377109 T := w239502 D.mod.pos (D.mod.hs i).1
theorem w764637 (D : w063846 I C' t S X Z T ξ ev N) (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ w377109 p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.w715738 p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ w584219 φ (w054908 D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact w250134.w160371.2 fun O h h' => w250134.w160371.1 (w810138.w527224.R.w532761 φ (w054908 D i)) O
      (fun k => by simpa only [w892296] using h (finSuccEquiv n k)) h'
  · have := w892296 (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, w250134.v939105 φ (w054908 D _) (w250134.w713358 _ (w054908 D) Q), w250134.w921950 φ (w054908 D), b']
theorem w725043 (hi : w481271) (lw : Lw g M) (D : w063846 I C' t S X Z T ξ ev N) (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : v574918 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * w204465 L c₀ (w210497 j p.2.1) a ∈ w377109 p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => w250134.w160371.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, w564880, w269440⟩ := w764637 D C hp
  obtain ⟨p1, p2, w042049⟩ := w418002 C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => w250134.w160371.1 (w564880 i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have w247127 : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := w810138.w527224.R.w841299 (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (w651982 lw) _ p1 O B p2 v2 hB (fun c => w042049 c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' w247127 _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← w042049]
    cases j
    exacts [(w190973 (le _) (fun _ => le _) ty.2.1 hc).ge, (w190973 (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, w802905, w538570, -, w179563, -, w413218, ⟨U, u1, w780697⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have w579066 : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (w825271 C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [w269440 Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w250134.w713358 O mem Q))
    have := key _ ((one_le_inv₀ w579066).2 (pow_le_one' w247127 X)) ⟨U, u1, fun c hc => by
      have hc' := w413218 c (Finset.disjoint_left.1 w780697 hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, w179563 c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, w810138.w527224.R.w841299 (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ w579066, mul_one, ← w042049, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (w538570 c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) w802905).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' w247127 (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ w579066.ne', one_pow]
end
end w228282.w642562.w172155
