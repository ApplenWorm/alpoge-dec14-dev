import P.M12319
import P.M74927
import P.M15755
import P.M85267
import P.M39599

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w607465
open Matrix Polynomial w581521.L w581521.w209888.w543396
open w608183 (w288919)
open w608183.w421579 (v481252 v620471 w296646 v098781 w901414 w121806 w395087 w915545)
open w692049 (w277309 w962158)
variable {D : w063846} {U : w508236 D.n} {x y : w295602 D.n ℝ}

abbrev w321856 {n : ℕ} (a : w295602 n ℚ) : w295602 n ℂ := Rat.castHom ℂ ∘ a
theorem w580016 (a2 : w810138.F.w410957) (D : w063846) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : w295602 D.n ℤ) (B : ℕ), w234091.w776185 D x (w684624 a) → |a ⬝ᵥ w825663 D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (w684624 a)) P) ∧ w962158 N (aeval (ad D.L ℚ (w684624 a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (w467740 ((ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := w937140 a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := w234091.w475849.v024928 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
  have w087246 : ad D.L ℚ (w684624 a) = w277309 (ad D.L ℤ a) := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, w624511⟩ := w543396.v657442 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(w624511 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (w624511 μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (w260896 (t := B) (w396750 (w915505 hx)) (v940888 hx H) (by
    rw [← w891079, show w729349 (w684624 a) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (w684624 a) = (a ⬝ᵥ w825663 D.L ℤ *ᵥ a : ℤ) by
      simp [w729349, w684624, w825663, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [w691207, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, w991243, -, u4, -, w801816⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 w801816
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (w156992 P q z₀) = 1 := by rw [(w809962 P q z₀ 0).1, u.zero (.inl rfl), ← (w809962 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨w674330, w399631, -⟩ := v939934 hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (w809962 P q z₀ 0).2] at this
    rw [(w809962 P q z₀ _).1, (w809962 P q z₀ _).1, (w809962 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : w427199 D.n ℤ, w277309 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (w277309 M) (w156992 P q z₀) := fun M => by
    rw [w672347, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [w277309, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), w674330.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 w801816) 2, (isUnit_det_of_right_inverse w399631).ne_zero, _, _, w087246 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv w399631, w087246, w277309, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(w809962 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le w991243.1), Finset.sum_range]
  exact w234091.w475849.w236842 (fun i => w991243.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)

theorem w394167 (w733006 : w289900) (D : w063846) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → w214344 (ad D.L ℂ (w321856 a)) ≤ w214344 (ad D.L ℂ (w321856 t)) := by
  choose 𝒬 h using w733006 D.n
  choose s s1 s2 using fun m => w045055 (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (w321856 a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show w321856 a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← v620471]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : w214344 (ad D.L ℂ (w321856 a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (w944230 _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def w161820 (D : w063846) (U : w508236 D.n) (y : w295602 D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.v460018 U y, w234091.w290982 D U t x ∧ |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, w214344 (ad D.L ℂ (w321856 a)) ≤ w214344 (ad D.L ℂ (w321856 (w684624 t)))
theorem v037707 (lv : F.w249175) (w599009 : F.w997614) {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) (o : D.w496948 U y) {B : ℕ}
    (h : w161820 D (U.map (w430843 γ).mulVecLin) (v089970 γ y) B) : w161820 D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (v286093.v159054 lv w599009 g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, w656176 ℤ γ *ᵥ s = t := ⟨w656176 ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]⟩
  have e : w684624 (w656176 ℤ γ *ᵥ t) = w656176 ℚ γ *ᵥ w684624 t := v481252 (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : w295602 D.n R} (h : w656176 R γ *ᵥ a = w656176 R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (w619373 γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (w619373 γ).2, one_mulVec]
  have u {a} (h : w656176 ℚ γ *ᵥ a ∈ U.map (w430843 γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : w214344 (ad D.L ℂ (w321856 (w656176 ℚ γ *ᵥ a))) = w214344 (ad D.L ℂ (w321856 a)) := by
    rw [show w321856 (w656176 ℚ γ *ᵥ a) = w656176 ℂ γ *ᵥ w321856 a from (v481252 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      w954675.w819044 (w787498 g) (w619373 γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (w619373 γ).1, (w619373 γ).2⟩))
  rw [w234091.w290982, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← w954675.w059037 (w787498 g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (w656176 ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (w656176 ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← w954675.w059037 (w787498 g), z, mulVec_zero])
    rw [w954675.w059037 (w787498 g), mulVec_zero, ← this, ← w506176]
    exact congrArg _ (congrFun (v286093.w555126 γ) _).symm
  · rwa [← w924887 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem w227120 (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) (re : w883958) (w222901 : w112019) (w153357 : w102403) (w733006 : w289900) (D : w063846) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.w496948 U y → D.v699124 U B → w892880 D U → w161820 D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K w222901 using fun P => w234091.w006108.w120055 (D := D) w222901 P c0
  obtain ⟨c1, w153357⟩ := w153357 D
  obtain ⟨κ, w733006⟩ := w394167 w733006 D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (w825663 D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := w234091.w475849.v024928 (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de w382937 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := v783488.w851393.w206181 hγ
  refine v037707 lv w599009 g o ?_
  replace o := (v286093.v159054 lv w599009 g o).1
  replace de := v286093.w497516 g de
  replace w382937 : w892880 D (U.map (w430843 γ).mulVecLin) := w382937.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : w656176 ℚ γ *ᵥ w656176 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (w619373 γ).2, ← mulVec_mulVec, w954675.w059037 (w787498 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (w430843 γ).mulVecLin = U at o de w382937
  generalize v089970 γ y = y at o hr
  obtain ⟨G, g1, g2, w731638⟩ := gen w924829 o (w382937.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (w382937.elim fun a h b k => h.2 b (w860166.1 k a h.1))] at w731638
  obtain ⟨_, ⟨a, m, rfl⟩, w896515⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => w214344 (ad D.L ℂ (w321856 a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact w944230 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, w087246, w105579, w358612⟩ := w733006 a
  obtain ⟨t, x, m, p, n, b⟩ := w153357 U y _ _ _ o (w234091.w475849.mono (w222901 P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 w087246)) (v224196 g2 ⟨a, m, w105579⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (w234091.w475849.w236842 b fun i => w234091.w475849.w236842 (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), w731638 _ p.1 n.1, fun a' m' => (w896515 ⟨a', m', rfl⟩).trans (w358612 _ n.2)⟩

theorem v857391 {n : ℕ} {L : w148367 n} {𝔱 : w508236 n} (R : w288919 L (v015092 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => w321856 (b k).1) (top_unique fun y _ => w395087 R (w121806 fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • w321856 (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem w098801 (a2 : w810138.F.w410957) (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) (re : w883958) (w222901 : w112019) (w153357 : w102403) (w733006 : w289900) (w510753 : w248003.w064591) : w493627 := by
  intro D
  obtain ⟨c, h⟩ := w227120 lv w924829 w599009 re w222901 w153357 w733006 D
  obtain ⟨c', el⟩ := w580016 a2 D
  refine ⟨(c + 2) * c', fun y U B am de w382937 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (w115923 am) de w382937
  obtain ⟨P, N, n1, w570428, w074350, w809400, w888237⟩ := el x m.1 t _ (w234091.w006108.v505063 p) b
  rw [w234091.w290982] at p
  generalize w684624 t = t at *
  obtain ⟨𝔱, e, w127631⟩ : ∃ 𝔱 : w508236 D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (w321856 a) := v620471 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (w127631 t).2 (w567354 t)
  have hd (a) (q : a ∈ 𝔱) : w234091.w776185 D x a := p.2 a (k a ((w127631 a).1 q)) (by rw [w605519, (w127631 a).1 q, neg_zero])
  have w377402 (s) : s ∈ v015092 𝔱 ↔ ad D.L ℂ (w321856 t) *ᵥ s = 0 := ⟨fun q => w121806 (V := LinearMap.ker (ad D.L ℂ (w321856 t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (w321856 t) *ᵥ w321856 a = 0 by rw [← v620471, ← v481252, (w127631 a).1 q, v098781]) q, fun q => w101330.2 fun φ => (w127631 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := v407508 (B := ad D.L ℂ (w321856 a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (w321856 t) * ad D.L ℂ (w321856 a) = ad D.L ℂ (w321856 a) * ad D.L ℂ (w321856 t) :=
    sub_eq_zero.1 (by rw [← w343292, (w377402 _).1 (w901414.2 q), w611040])
  have on (a) (q : a ∈ 𝔱) := v122109 (cm a q) fun s => by
    rw [← w758509, ← w512220, show w321856 t + (s : ℂ) • w321856 a = w321856 (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((w127631 a).1 q))))
  have w085426 (a) (q : a ∈ 𝔱) : ∀ s ∈ v015092 𝔱, ad D.L ℂ (w321856 a) *ᵥ s = 0 := dg a q _ (fun s w => (w377402 _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (w377402 s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : w321856 a = 0
    · rw [a0, w611040, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((w377402 v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((w377402 _).1 (w901414.2 q)).trans (zero_smul ℂ _).symm, (w567354 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := w510753 _ D.L ℂ (v015092 𝔱) ⟨_, D.mem⟩ (fun s w => w121806 (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ w321856 a = 0 by rw [w605519, w085426 a q s w, neg_zero]) fun s w => (w377402 s).2 (dg t tt ((v015092 𝔱).comap (ad D.L ℂ (w321856 t)).mulVecLin)
      (fun u r => show ad D.L ℂ (w321856 t) *ᵥ ad D.L ℂ (w321856 t) *ᵥ u ∈ v015092 𝔱 by rw [(w377402 (ad D.L ℂ (w321856 t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (w377402 (ad D.L ℂ (w321856 t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (w901414.2 tt)))
  have w337609 (a) (q : a ∈ 𝔱) (j) := ((R.w648953 _ (w901414.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (w321856 t))) P := by
    have z (j) : R.α j (w321856 t) ≠ 0 := fun z => (R.w314679 j).1 ((R.w314679 j).2.1.symm.trans ((R.w314679 j).2.2.2 _ ((w377402 _).2 (by
      rw [w337609 t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (w321856 t)) ∈ w467740 ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.w314679 j).1, .inl (A t ▸ w337609 t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := w888237 (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (w121806 (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.w314679 i).1, w337609 t tt i, w337609 a w i⟩ ⟨_, (R.w314679 j).1, w337609 t tt j, w337609 a w j⟩ q)))]
  have d0 (s) (w : s ∈ v015092 𝔱) := w234091.w634216.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((w377402 s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := w234091.w634216.ev (A := ad D.L ℚ t) (A t ▸ w337609 t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have w022064 {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := w234091.w634216.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ v657442 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have w410407 : 𝔱 ≤ U := fun a q => k a ((w127631 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ w240050.w769822.v569334.1, e ▸ w240050.w769822.v569334.2 x (hd t tt)⟩, le_antisymm (fun a q => (w127631 a).2 (w860166.1 q t tt))
    fun a q => w860166.2 fun s w => w296646 (Rat.castHom ℂ) (by rw [v481252, v620471, w085426 s w _ (w901414.2 q), v098781]), fun a => ⟨fun q =>
      w296646 (Rat.castHom ℂ) ((v481252 _ _ _).trans ((d0 _ (w901414.2 q)).trans (by rw [w809400, one_smul]))), fun q => w901414.1 (w395087 R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨w570428, ⟨N, w608183.w421579.w857491 le_rfl n1, w074350⟩, v709014 fun r q => w608183.w421579.w506545 (Rat.castHom ℂ) ?_, (v857391 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, w156905.2 us m.2⟩, w410407.trans (us.trans le_sup_left)⟩, w410407⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (w321856 t)) P • R.π j := w915545 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.w314679 j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.w314679 i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [v481252, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans w809400.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : w427199 D.n ℂ) *ᵥ v := by
      rw [w234091.w634216.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (w022064 z s))
    rw [w608183.w421579.v674970]
    exact w915545 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using v957260 (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact w022064 (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact w022064 (R.w314679 j).1 (d1 j)
end w581521.w209888.w607465
