module
public import P.M57827
public import P.M89702

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace w461327.J
open H

theorem w319869 {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (w160042 : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (w456038 : p ^ (1 / 4 : ℝ) ≤ k) (w475049 : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (w109557 : 0 < D)
    (w387423 : D ≤ 360 * d) (h0 : 0 ≤ h) (w282519 : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := v818318 hB (by omega) (by push_cast; linarith) hp
  have w971503 : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ w971503).trans hp
  have w450000 := (one_le_rpow p1 (by norm_num)).trans w456038
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 w109557
  have d0 : 0 < d := by linarith
  have w413276 : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have w823203 := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans w456038
  rw [e] at w823203 h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have w643057 : B ≤ B ^ 2 := le_self_pow₀ w971503 two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact w387423.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ w450000 two_ne_zero).trans w475049)
  have w560602 : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) w413276) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans w450000)
  refine v578396 (r := √k) (D := D) hB w160042 AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le w823203)) h0 w282519 (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have w747348 : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have w583709 : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add w747348 w583709) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have w747348 : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) w971503).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans w823203))
    have w583709 : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ w971503 three_ne_zero)) hd
    have w462446 := mul_le_mul_of_nonneg_right w583709 h0
    have w810668 := mul_le_mul_of_nonneg_right w475049 w282519
    refine (mul_le_mul_of_nonneg_right w747348 w282519).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le w450000))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : w892617 p}

theorem w164584 (hE : Ext) (S : w386868 ι τ φ) : ∃ j, ι j = w949631 τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [w102934 r, a]

theorem v537254 (hW : w952240) (hE : Ext) (hS : v405171) (hC : v089376) (hA : w744183) (hI : v879065) {A E d : ℕ}
    (H : w908563.w403962 A E) (w903925 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ w794211 φ) (hK : finrank ℚ K ≤ 60 * d) (S : w386868 ι τ φ) (ce : w106374 p τ) {j : K}
    (hj : ι j = w949631 τ) (hϖ : p * w455305 p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := w185914 τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := w676153 ι (a := j) three_ne_zero ((v638593 P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := w676153 ι₁ (a := f₁ j - 1728) two_ne_zero
    ((w603573 P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := v144756 ι₂ hE (fun σ => w847327 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := w048198 hS S.cm u.1 r
    obtain ⟨c', k'⟩ := w048198 hS S.cm v.1 r'
    have t := w063407 r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : w386868 (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := w164584 hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, w573381⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have w542239 : i = u ^ 3 := inj (by rw [map_pow, hi, hu, v638593])
  have w136914 : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, w573381, ← w603573, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← w388556 (f₂.comp f₁), ← e, (hW K₂).2.2.1, w388556] at hϖ
  have w444354 := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := w552000 i
  refine w319869 (d := d) (k := w794211 φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (w608361 hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i w903925 hi S' ce (Nat.cast_le.1 h) hL)
    (w521548 hW H (by omega) w542239 w136914 (w542239 ▸ pow_ne_zero _ fun z => (w427085 S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (w136914 ▸ pow_ne_zero _ fun z => (w427085 S.cm).2 (by rw [← w573381, z, map_zero]))))
    (hI p L _ _ φ i w903925 hi S' ce)
  · rw [w794211, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem w196508 (hW : w952240) (hE : Ext) (hS : v405171) (hC : v089376) (hT : w748991) (hM : w615998) (hD : Dual) (hP : w875754)
    (hA : w744183) (hI : v879065) : w908563.v352836 := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have w971503 : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : w892617 p), finrank ℚ K ≤ 60 * finrank ℚ F →
        w386868 ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n w570428 w809400 h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have w903925 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨w903925, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ w903925 S₀
    have k : ∀ φ : w892617 p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ w794211 φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w971503 (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold w794211; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [w794211, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast w570428
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @v537254 p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H w903925 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := w164584 hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', w889717, x, d⟩ := hD p K ι τ φ w903925 S y ce
      obtain ⟨j', hj'⟩ := w164584 hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j w903925 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' w889717 hj' (((hP p K ι τ' j' w903925 hj').2 τ j _ hj (w633604 x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j w903925 hj).1 φ S y).trans (by gcongr; linarith [w552000 j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w903925, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p w903925 cm
    have : w908563.w524132 W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨w903925, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p w903925 cm).2 z
      show w908563.v362696 W p ∧ ¬w908563.v131027 W p from w (k K ι τ φ u v).1
    tauto

end w461327.J
