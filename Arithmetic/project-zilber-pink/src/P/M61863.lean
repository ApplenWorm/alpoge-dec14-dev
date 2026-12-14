import P.M33808
import P.M78918
import P.M94571

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.w452652
open Matrix MvPolynomial w581521.W.w438850 w581521.w632733.K
open W (w134706 v413262 v441415 v658437 w241030)
variable {A κ : Type} {Y : Set A} {k k' : ℕ} {a : A → κ → ℂ} {f : A → ℂ}

def v516306 (Y : Set A) (k : ℕ) (f : A → ℂ) : Y → Polynomial ℂ := fun y => Polynomial.X ^ k * Polynomial.C (f y)
theorem v776099 (h : W.Int Y Set.univ k f a) : IsIntegral (v439092 Y 1 a).range (v516306 Y k f) :=
  let ⟨P, m, e⟩ := w699830 h; ⟨P.map (v439092 Y 1 a).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem v570701 (h : IsIntegral (v439092 Y 1 a).range (v516306 Y k f)) : W.Int Y Set.univ k f a := by
  obtain ⟨p, hp, he⟩ := h
  choose q hq using fun m => (p.coeff m).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, Finset.sum_range] at he
  generalize p.natDegree = N at he
  have lt := Polynomial.degree_sum_fin_lt fun m : Fin N => homogeneousComponent ((N - m) * k) (q m)
  refine ⟨_, Polynomial.monic_X_pow_add lt, fun m => ⟨?_, fun _ => trivial⟩, fun y hy => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow, Polynomial.coeff_add,
      Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    refine .add ?_ (.sum _ _ _ fun i _ => ?_)
    · split_ifs with e
      exacts [by simpa [e] using isHomogeneous_one κ ℂ, isHomogeneous_zero _ _ _]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with e
      exacts [e ▸ homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · have := congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff (N * k)) he
    simp only [Pi.add_apply, Finset.sum_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Pi.mul_apply, Pi.pow_apply, v516306, mul_pow,
      ← pow_mul, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm k, Polynomial.coeff_X_pow_self, one_mul] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    refine (add_comm _ _).trans (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_)) this)
    rw [show N * k = (N - m) * k + m * k by rw [← add_mul, Nat.sub_add_cancel m.2.le], Polynomial.coeff_mul_X_pow]
    exact (w287206 Y 1 a (q m) ⟨y, hy⟩ _).symm.trans (congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff _) (hq m))
theorem w926593 {r : ℕ} {u : A → Fin r → ℂ} (h : ∀ l, W.Int Y Set.univ k (u · l) a) {c : ℂ} (c0 : c ≠ 0) {x} (e : ∀ y ∈ Y, c * f y = x ⬝ᵥ u y) :
    W.Int Y Set.univ k f a := v570701 <| by
  convert IsIntegral.sum (s := Finset.univ) _ fun l _ => (v776099 (h l)).smul (c⁻¹ * x l) using 1
  funext y
  simp only [v516306, (eq_inv_mul_iff_mul_eq₀ c0).2 (e y y.2), dotProduct, Finset.mul_sum, map_sum, Finset.sum_apply, Pi.smul_apply,
    Polynomial.smul_eq_C_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem w120296 (h : W.Int Y Set.univ k f a) {ρ : ℂ} (n : ρ ≠ 0) : W.Int Y Set.univ k f fun y => ρ • a y := by
  obtain ⟨P, m, h, e⟩ := h
  refine ⟨P.map (aeval fun o => C ρ⁻¹ * X o : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, m.map _, fun j => ⟨?_, fun _ => trivial⟩, fun y u => ?_⟩
  · rw [m.natDegree_map, Polynomial.coeff_map]
    exact one_mul (_ * k) ▸ (h j).1.aeval _ fun o => isHomogeneous_C_mul_X _ o
  · rw [Polynomial.eval₂_map, ← e y u]
    congr 1
    exact ringHom_ext (by simp) (by simp [n])
theorem w058521 (h : W.Int Y Set.univ k f a) (w450000 : 0 < k) {y : A} (u : y ∈ Y) (z : a y = 0) : f y = 0 := by
  obtain ⟨P, m, h, e⟩ := h
  have := e y u
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, z, Finset.sum_eq_zero fun j l =>
    mul_eq_zero_of_left ((RingHom.congr_fun eval_zero _).trans ((h j).1.coeff_eq_zero (by
      rw [map_zero]; exact (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 l)) w450000).ne))) _, zero_add] at this
  exact pow_eq_zero_iff'.1 this |>.1
theorem v918387 {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {e : ℕ} {x : κ → R} {F : Fin e → R} (i : AlgebraicIndependent ℂ F)
    (h : ∀ r : R, IsIntegral (Algebra.adjoin ℂ (Set.range x)) r) : ∃ J : Fin e → κ, AlgebraicIndependent ℂ fun j => x (J j) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := ⟨fun r => (h r).isAlgebraic⟩
  obtain ⟨t, w684822, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 (i.cardinalMk_le_trdeg.trans ht.cardinalMk_eq_trdeg.ge)
  choose J w513829 using fun j => w684822 (ι j).2
  exact ⟨J, (funext w513829).symm ▸ ht.1.comp ι ι.injective⟩
theorem v777704 {e : ℕ} {b : A → Fin e → ℂ} (w450000 : 0 < k) (w805103 : 0 < k') (ne : Y.Nonempty)
    (ir : w346320 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k) (hb : v658437 Y b)
    (hi : ∀ j, W.Int Y Set.univ k' (b · j ^ k) a) : ∃ J : Fin e → κ, v658437 Y fun y => a y ∘ J := by
  haveI := W.w438850.v202846 ir ne
  set φ := v439092 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k with w607904
  have ev : ∀ {τ : Type} (g : τ → κ ⊕ Fin e) P, (aeval (fun o => φ.rangeRestrict (X (g o))) P).1 = v439092 Y (Sum.elim 1 (fun _ => k') ∘ g)
      (fun y => Sum.elim (a y) (fun j => b y j ^ k) ∘ g) P := fun g P =>
    (comp_aeval_apply (fun o => φ.rangeRestrict (X (g o))) φ.range.val P).trans (congrArg (aeval · P) (funext fun o => aeval_X _ (g o)))
  have w768789 : AlgebraicIndependent ℂ fun j => φ.rangeRestrict (X (.inr j)) := algebraicIndependent_iff.2 fun P z => by
    have z : v439092 Y (fun _ => k') (fun y j => b y j ^ k) P = 0 := (ev .inr P).symm.trans (congrArg _ z)
    have c : ∀ y P, Polynomial.expand ℂ k' (v439092 Y 1 b (expand k P) y) = Polynomial.expand ℂ k (v439092 Y (fun _ => k') (fun y j => b y j ^ k) P y) :=
      fun y P => by
        induction P using MvPolynomial.induction_on with
        | C c => simp [v439092]
        | add _ _ i i' => simp only [map_add, Pi.add_apply, i, i']
        | mul_X _ j i => simp only [map_mul, Pi.mul_apply, i]; refine congrArg _ ?_; simp only [v439092, expand_X, map_pow, aeval_X, Pi.pow_apply, map_mul,
            Polynomial.expand_X, Polynomial.expand_C, Pi.one_apply]; ring
    refine expand_injective w450000 ((sum_homogeneousComponent _).symm.trans ((Finset.sum_eq_zero fun j _ => hb j _
      (homogeneousComponent_isHomogeneous _ _) fun y u => (w287206 Y 1 b _ ⟨y, u⟩ j).symm.trans ?_).trans (map_zero _).symm))
    rw [(Polynomial.expand_eq_zero w805103).1 ((c ⟨y, u⟩ P).trans (by rw [z, Pi.zero_apply, map_zero])), Polynomial.coeff_zero]
  set s := Set.range fun i => φ.rangeRestrict (X (.inl i))
  have it : ∀ x : φ.range, IsIntegral (Algebra.adjoin ℂ s) x := fun x => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C c => exact (φ.rangeRestrict.commutes c).symm ▸ isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add _ _ i i' => exact map_add φ.rangeRestrict _ _ ▸ i.add i'
    | mul_X _ o i =>
      rw [map_mul]
      refine i.mul ?_
      rcases o with o | o
      · exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ s))
      · obtain ⟨P, m, z⟩ := w699830 (hi o)
        refine ⟨P.map (aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : _ →ₐ[ℂ] Algebra.adjoin ℂ s).toRingHom, m.map _, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_map]
        refine (Polynomial.hom_eval₂ _ _ φ.range.val.toRingHom _).trans (Eq.trans ?_ z)
        congr 1
        · exact RingHom.ext fun Q => (congrArg Subtype.val (comp_aeval_apply _ (Algebra.adjoin ℂ s).val Q)).trans (ev .inl Q)
        · exact aeval_X _ _
  obtain ⟨J, w513829⟩ := v918387 w768789 it
  refine ⟨J, fun j P h z => algebraicIndependent_iff.1 w513829 P ?_⟩
  exact Subtype.ext ((ev (.inl ∘ J) P).trans (funext fun y => (w356566 Y 1 (fun y => a y ∘ J) h y).trans (by rw [z y y.2]; simp)))
theorem v563462 [Fintype κ] {ι : Type} [Fintype ι] {d : ι → ℂ} {U T : ℝ} (w647341 : 0 ≤ U) (l : Fintype.card ι ≤ T) (h : ∀ o, w134706 U (d o)) :
    w134706 (T * U) (∏ o, d o) ∧ ∀ o, v441415 Y U k (fun y => d o * f y) a → v441415 Y (U + T * U) k (fun y => (∏ o, d o) * f y) a := by
  classical
  have p : ∀ s : Finset ι, w134706 (T * U) (∏ o ∈ s, d o) := fun s => W.w249835.mono (W.w249835.v227210 s d _ fun o _ => h o) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.card_le_univ).trans l) w647341)
  refine ⟨p _, fun o u => ?_⟩
  simpa only [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ o)] using
    (W.w703024.w255593 _ _ κ _ _ _ _ 1 _ _ 0 one_pos u).2.2.2.1 _ (p (Finset.univ.erase o))

theorem v163401 : w765430 := fun w059037 li n => by
  obtain ⟨c₁, li⟩ := li n
  choose c₂ w072722 using rel
  obtain ⟨c, hc⟩ := w209888.w417231.w240538 ((1 + .X) * (4 * ((2 * .X ^ 2 + 2 * .X) ^ c₁ + .X + .X ^ (1 + n ^ 2 + 2 * n)) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e +
    (.X * (.X ^ (1 + n ^ 2 + 2 * n) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e + 2 * .X ^ 2))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun D r M w z Δ w807418 w894099 E k k' m m' r' a b u S B w858269 w450000 w805103 w828703 w302158 fa fb w542239 sp it ⟨I, ib⟩ w277002 hS => ?_⟩
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, ch⟩ := ex w059037 hβ
  have M0 := E.pos.2.1
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.v426578 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans w807418
  have cl := Finset.single_le_sum (f := c₂) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le en))
  have w512847 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.v426578 D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left w807418 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize ∑ e ∈ Finset.range (n + 1), c₂ e = c₃ at hc cl
  generalize 1 + n ^ 2 + 2 * n = g at hc w512847
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have w124289 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have w039685 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 w124289 w039685 ⊢
  have w744651 : 0 ≤ T := w858269.trans w039685
  have w407476 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have w219224 : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have w338389 : ∀ l, D.w387038 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have w294984 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 w338389 w542239).trans (w512847 _ w219224))).trans w407476
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.w387038 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, v413262 B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, w134706 ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ w807418 w894099 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨w302158.1, fun j v => w302158.2 j (by omega)⟩ w338389 w542239 (fun j => ⟨e ▸ w638585 (fa j) k₂, (sp _).1 (e ▸ w638585 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, w253539, n _ w253539⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.w249835.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.w249835.mono (mul_pow s _ _ ▸ W.w249835.pow (h.2 i) k₂) (mul_le_mul (by linarith) w039685 w858269 w744651)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le w219224)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.w249835.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, w702372, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb w277002 fun y v => (hS y v).2.1
  obtain ⟨l', α, w796452, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => w277002 y v (funext fun j => (pow_eq_zero_iff'.1
    (w058521 (w926593 (fun i => (it i).1) w702372 fun y v => eγ y v j) w805103 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, w973590⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) w805103
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, w973590]; field_simp
  have ia := fun i => w120296 (it i).1 (ρ := ρ) fun z => div_ne_zero w796452 w702372 (by rw [← w973590, z, zero_pow w805103.ne'])
  have fa : ∀ i, D.w387038 M k fun y => (ρ • a y) i := fun i => w793679 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have w755921 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.w387038 M (k' * k) f →
      (∀ j, D.w387038 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.v426578 D + 1) → _, v658437 D.X fun y => b y ∘ I) →
      (∀ i, w134706 V (α i)) → (∀ j i, w134706 V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ w134706 ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ v441415 D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ w450000 w805103 w828703 w511031 fb it ib hα hγ eα eγ => by
    obtain ⟨d, w761428, h, h'⟩ := w072722 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.w942729 E M0 w805103 (by
      rintro (_ | o); exacts [w511031, (mul_one k').symm ▸ fb o]) w302158 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, w368920⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) w450000
      have q : ∀ x α, (∀ i, w134706 V (α i)) → l * x = α ⬝ᵥ u y → w134706 (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [w368920, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact w779333.v580090 h hs
      refine ⟨t, fun z => mul_ne_zero s0 w702372 (by rw [← w368920, z, zero_pow w450000.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (w302158.1 v)), w779333.v485831 w450000 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (w302158.1 v) o))])
      (w512847 _ (by nlinarith))) ib (w926593 it w702372 eα)
    have w828703 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast w828703
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.v426578 D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, w761428, W.w249835.mono h le, w986837 h' le⟩
  choose d n1 h2 h3 using fun i => w755921 k k' m' _ b _ γ w450000 w805103 (by omega) (w638585 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have w001209 : ∀ o, D.w387038 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, w638585 (fb _) k]
  choose d' w570428 h4 h5 using fun j => w755921 k' k m _ (fun y => ρ • a y) _ α w805103 w450000 (by omega) (w638585 (fb j) k) fa ia (v777704 w450000 w805103 ⟨_, w253539⟩
    (fun j j' P P' p p' e => ch.w979629 (w001615 w001209 p).1.1 (w001615 w001209 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => w926593 ia w702372 fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have w647341 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have w828703 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @v563462 _ κ D.X k a f _ _ _ (Sum.elim d d') _ T w647341 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, w570428 o]), W.w249835.mono (sc _ 0 b 0).1 (by linarith),
    fun i => w986837 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => w986837 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩

end w581521.w632733.w452652
