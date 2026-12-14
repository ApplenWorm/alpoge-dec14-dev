import P.M22446
import P.M77963
import P.M71098

set_option autoImplicit false
noncomputable section
namespace w399838.C.w816299
open MvPolynomial hiding funext
open w581521 w581521.w704916 Fintype
open w704916.P (w644635)
open w397618 (w534253 w340002)
open M (w594299 w467740 v132643 w618418 v893965)
open w060607 (w758391 w172116 w907492 w913296 w100780)
open scoped Classical
variable {T : w534253} {m : T.w558391} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem v939105 {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, w586492, a, c⟩ := h
  refine mul_right_cancel₀ w586492 ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (w644635 (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem v424036 (h : v893965 x) : ∃ ε, w997872 x ε := by
  obtain ⟨L, ε, a, -⟩ := w306132 T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.w101846 _).1 ⟨f, rfl⟩
    obtain rfl | w586492 := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 w586492
    exact ((a f _).1 ⟨j, p, w158131 p, g, w158131 g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 w586492),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (w172116 p l) (w172116 r l)⟩
theorem w336246 (h : w467740 m R Φ) (l : R ≤ R') : w467740 m R' Φ := h.imp fun _ q => ⟨w172116 q.1 l, q.2⟩
theorem w862962 (h : v132643 m b) : w053306 b fun j => w467740 m (A j b) := w209509 (c := algebraMap w340002 T.R) (ρ := m.z) h.1 h.2.1
theorem w310537 (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ w644635).2 fun z => h (by rw [z, map_zero])
theorem w866624 {a : w688233 m n} (h : a.w231743 x) : w594299 m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem w308761 {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : w467740 m (A j b) Φ) (d : T.v593690 e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ w299855 b (w278668 T) (w605798 m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := w154490 d (fun i => w777020 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨w023242 m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ w060607.w031921 (w060607.w008539 (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [w550834 m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem w011656 (c : m.κ →₀ ℕ) : m.v454453 c = aeval m.z (monomial c (1 : w340002)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem w015952 (h : v132643 m b) {c} (k : c ∈ m.χ) : v071449 b (monomial c (1 : w340002)) :=
  ⟨(isHomogeneous_monomial _ (m.w872670.2 c k)).totalDegree_le.trans h.2.2.1, w060607.w730497 ((w052165 h.1).w226452 (j := 0) (.inr (.inl rfl))) _⟩
theorem w897069 (a : w688233 m n) (h : a.w231743 x) : T.v593690 (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact w957251 m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem v779951 (g : w265480 F) (w853816 : M.w273120 F) (w446381 : w176375 F) (w536605 : M.w530540 F) (s : w618418 m R) (a : w688233 m n) (h : a.w231743 x) (i l) : ∃ r,
    T.v593690 (T.k * (T.n + 1) + 1) r ∧ w467740 m (F^[8] R) r ∧ T.φ (a.d i (w605798 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, w080042⟩ : ∃ r ∈ T.v062926 m.Γ, T.v593690 (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (w605798 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact w343955 m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (w853816 T m R s.1).2.1
  obtain ⟨ε, p⟩ := v424036 ge
  have s' := fun j : ℕ => w249396 s.1 (J.w844177 g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.w231743 ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (w866624 v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.w765278 R (w594299 m ξ) (ε (w605798 m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show v071449 R (-X l : MvPolynomial m.κ w340002) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (w052165 s.1.1).w226452 (j := 0) (by split_ifs <;> simp)⟩
        · simpa using w913296 o (a.I 0)
        · simpa [Polynomial.coeff_X] using w907492 (σ := m.κ) (w060607.w031921 (K := w340002) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, w594299] using v939105 (p.2 _) ((congrArg (· * _) (w088389 m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (w310537 v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, w087246, w105579, w358612, w862949⟩ : K.R.w765278 (F^[3] R) (w594299 m ξ) (ε (a.d i (w605798 m (a.I 0) l))) := K.R.w797135 (K.R.w595906
    (w446381 T m _ (s' 2) ξ ε p n a i _ v (K.R.w595906 (K.R.w294307 s.1.1 s.1.2.1 t) (w276988.w283641 (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := w370018 (K := w340002) (s' 3).1 (s' 3).2.1
  have w : aeval (w594299 m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, w496953]; rfl
  have B := s.1.1
  refine ⟨r, r2, w336246 (((w536605 T m _ (s' 7) r).2 ?_).2.2.1 _ ((w693945.ad B (w693945.v665522 B (w693945.v381367 s.1.2.2.2.2.1) (w693945.ad B (j := 0) s.1.2.2.2.1 o))
    (w693945.v381367 o)).trans (w276988.w283641 (i := 0) g R)) r2 r1) (st 7), w080042⟩
  rw [Function.iterate_succ_apply']
  refine (w536605 T m _ (s' 6) r).1 ξ ge (K.R.w595906 (K.R.w294307 (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (w087246.trans (J.w844177 g (by decide) R)), fun k => ?_, ?_, fun z => w862949 (Polynomial.ext fun k => ?_)⟩) (w276988.w283641 g R))
  · exact w172116 (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (w105579 k)) (c.pow (j := 0) (w172116 p1 (J.w844177 g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans w087246))) (w276988.w283641 g R)
  · rw [← v939105 (p.2 _) w080042, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ w358612
  · simpa [w, (w866624 v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → w340002}
theorem conv (g : w524132 R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, w123946 (A j b) z → w901829 R' q z) {c : w340002 →+* B} {ρ : σ → B}
    {y : B} (p : w299855 b c ρ j y) : w901829 (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (w209509 (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (w299855 R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (w990633 (c := algebraMap ℤ w340002) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (w788649.w809888 g).1 u, v⟩))
    fun t => w884938 g (Sum.inr t)
  exact ⟨Q, (w788649.w809888 (w693945.w641148 g)).2 u, v⟩
omit [Fintype σ] in
theorem w979114 {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : w901829 R ρ y) : ∃ v : y ∈ S, w901829 R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem w044465 (pt : w188430) (s : v132643 m b) (a : v204123 m n) (a0 : T.ev x a.u ≠ 0) (w592866 : w467740 m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → w340002}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, w123946 R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap w340002 T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (w080042 : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : w671894 R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, w592866⟩ := w592866
  have v : ∀ x ε, a.w588642 x ε → w594299 m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * w594299 m x (a.I 0) = w594299 m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = w594299 m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (w866624 (w704916.P.w747505 a t.1)).1
    ⟨z, fun i => by simpa using v939105 (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => v939105 (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (w310537 z)]), (v939105 (t.2 _) w080042).trans (map_pow _ _ _)⟩
  have w012213 : ∀ x, T.ev x a.u = aeval (w594299 m x) P := fun x => by rw [w592866, w496953]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : w594299 m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.w617143 i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have w674330 := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (w236945 h g w674330 ((w693945.v381367 le_rfl).trans l)) ⟨_, e0⟩
  have h' := w236945 h g Function.injective_id le_rfl
  have c := w370018 (K := w340002) s.1 k
  have o : 1 ≤ A 7 b := w693945.w220534 s.1 (by decide)
  have u0 : w594299 m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (w060607.w826254 h' (w758391 ((w052165 s.1).w226452 (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := w974405 h' (w172116 (c.v121055 (c.mul (w913296 o (.inr none)) (w100780 w674330 p)) (c.w226452 (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((w012213 _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [w012213, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, w247127, w187560, w850106⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (w060607.w826254 h' (K.w891315.w174985 (algebraMap w340002 ℂ) (sq i)) (v1 i)).trans (w247127 i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (w850106.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((w187560 i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : w188430) (s : w618418 m b) (a : w688233 m n) (h : a.w231743 x) {c} (k : c ∈ m.χ) (w349351 : T.ev x (m.v454453 c) ≠ 0) (w093729 : T.ev x u ≠ 0) {E : ℕ}
    (w141970 : T.v593690 (E * (T.k * (T.n + 1) + 2)) u) (w926895 : E ≤ A 1 b) (w592866 : w467740 m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → w340002}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, w123946 R' (q i)) (w321856 : ∀ z, w123946 (A 30 b) z → w901829 R' q z)
    (du : ∀ i l, ∃ r, T.v593690 (T.k * (T.n + 1) + 1) r ∧ w467740 m b r ∧ T.φ (a.d i (w605798 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : v204123 m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.tow688233 = a ∧ T.ev x a'.u ≠ 0 ∧ w467740 m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ w495851 (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap w340002 T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = w299855 b (w278668 T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, w901829 (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, w878349 b m a (w467740 m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : w524132 R' := (w693945.w641148 B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := w310537 (w866624 h).1
  have r := w862962 s.1
  have w457948 : T.v593690 m.e (m.v454453 c) := w011656 c ▸ w777020 m (isHomogeneous_monomial _ (m.w872670.2 c k))
  have w942729 : w467740 m (A 0 b) (m.v454453 c) := ⟨_, w015952 s.1 k, w011656 c⟩
  have sU : w467740 m (A 7 b) (m.z (a.I 0) * m.J a.I * m.v454453 c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (w884938 (c := algebraMap w340002 T.R) B (a.I 0)) (s.2 a.I)) (r.le w942729))) w592866
  have w647341 : T.ev x (m.z (a.I 0) * m.J a.I * m.v454453 c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h w349351) w093729
  obtain ⟨J, w585370, w153466⟩ := w308761 (j := 0) z0 (s.2 a.I) (w897069 a h)
  obtain ⟨y, w223984, y2⟩ := w308761 z0 w942729 w457948
  obtain ⟨w, w247127, w187560⟩ := w308761 z0 w592866 w141970
  have w383021 : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.v454453 c * u) := by simp only [map_mul, ← w585370, ← w223984, ← w247127]; ring
  have w851666 : J * y * w ≠ 0 := fun z => w310537 w647341 (by rw [← w383021, z, map_zero, zero_mul])
  obtain ⟨v, w732818⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ w851666⟩
  have w284696 : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.v454453 c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← w383021, ← mul_assoc, ← map_mul, w732818, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (w605798 m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := w209509 (c := w278668 T) (ρ := υ) B n1
  have w586492 := w209509 (c := w278668 T) (ρ := w605798 m (a.I 0)) B s.1.2.1
  have up : ∀ j f, w299855 b (w278668 T) (w605798 m (a.I 0)) j f → w299855 b (w278668 T) υ j f := fun j f =>
    w990633 (.id _) (Option.some_injective _) fun _ => rfl
  have w743629 : w299855 b (w278668 T) υ 0 v := w884938 B none
  have w997307 := g.mul (g.le (g.mul w743629 (up _ _ y2))) (up _ _ w187560)
  have w628036 : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← w732818]; ring, one_pow, mul_one]
  have w685942 := fun i => w824441 (w278668 T) (a.d i)
  have d1 : ∀ i t, w299855 b (w278668 T) υ 8 (a.d i (w605798 m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, w042049⟩ := du i t
    obtain ⟨y', w182631, w682313⟩ := w308761 (j := 0) z0 p2 p1
    rw [w628036 (f := a.d i (w605798 m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, w585370, w042049, w182631])), pow_one]
    exact g.mul (g.le (up _ _ w682313)) w997307
  have d2 : ∀ i t, w299855 b (w278668 T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one w732818 |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.w226452 (.inr (.inr rfl))) (g.mul w743629 w743629))) (w610773 B s.1.2.1 g up _ (w685942 i) (d1 i)
        (w586492.le (w586492.mul (w586492.le (w586492.mul w153466 y2)) w187560)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, w299855 b (w278668 T) υ 12 (a.d i (Sum.elim (w278668 T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.w226452 (.inl (w685942 i _))) (d2 i)
  have w576969 := cd.trans ((w693945.v381367 le_rfl).trans l)
  have el := fun f (p : w299855 b (w278668 T) υ 30 f) => w979114 (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' w576969 l w321856 p)
  have cs : ((Finset.univ.image q : Finset w340002) : Set w340002) = Set.range q := by simp
  have cl : ∀ p, w467740 m (A 30 b) p → p ∈ Subring.closure (algebraMap w340002 T.R '' (Finset.univ.image q : Finset w340002) ∪ Set.range m.z) := fun p t =>
    (w979114 (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap w340002 T.R) (ρ := m.z) B' (le_trans (by simp) w576969) l w321856 t)).1
  let a' : v204123 m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (w278668 T ∘ q) υ)),
    ⟨w280750 (w280750 (w280750 (m.w617143 _) (w897069 a h)) w457948) w141970, c, k, u, rfl, Set.pair_subset (cl _ (r.le w592866))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (w310537 w647341)).2 (w284696.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => w867857 _)) (congrArg _ (funext (w088389 m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, w647341, sU, cs, ⟨w693945.v381367 w576969, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    w044465 pt s.1 a' w647341 sU (w693945.v381367 ((w693945.w743159 (by decide)).trans l)) cd (fun i => w758391 (sq i) (w693945.v381367 le_rfl))
      (fun _ => w867857 _) (w088389 m _) w284696⟩, fun _ => w867857 _, w088389 m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (w088389 m _ _).symm) ▸ w884938 B (some _), d3 i, fun j f t =>
    w610773 B n1 g (fun _ _ => id) _ (w685942 i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, w042049⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', w182631, w682313⟩ := w308761 (j := 0) z0 p2 p1
    rw [w628036 (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← w042049, map_mul, ← w585370]; ring) w182631.symm))]
    exact g.mul (g.le (up _ _ w682313)) (g.pow w997307 (w693945.v381367 e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, w247127, t, map_mul, ← w585370, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * w732818 + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ w153466)) w926895) (g.mul (g.mul w743629 (up _ _ w153466)) (g.le (up _ _ y2)))

end w399838.C.w816299
