import P.M66530
import P.M79764
import P.M99235
import P.M99017
import P.M03261
import P.M22545

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138 w810138.w645496 w810138.w645496.T IntermediateField
open W (w134706 v413262)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] w399838.A w299695.E
variable {g m N : ℕ} {τ τ' : w300491 g} {V : Fin m → v460876 g ℤ}
theorem w738598 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {c : ℝ} (hc : 0 < c) (w011638 : g ≤ w608293) (w229224 : c⁻¹ ≤ w608293) : ∃ C ≤ w399838.A 3 w608293, ∀ (τ : w300491 g) (A : v460876 g ℤ) (N : ℕ), v354052 c τ → v886128 A ∈ w713764 τ → w576462 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', w886459⟩ := w614009 g c hc w608293 w774495 w011638 w229224
  obtain ⟨C, β', w407511⟩ := w394268 (w613553 g) c' hc' _ (w299695.w524132.E w774495 2) (w299695.up (w299695.w079476 w774495 w011638)) β
  refine ⟨⌈C⌉₊, w399838.w651187.v663444 w774495 ((Nat.ceil_le.2 β').trans_eq (w299695.w579519 5 2 w608293)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, w630743, w367541, -⟩ := (w550940 g).1 τ r.1
  replace w630743 : _ = _ := w630743
  have w917840 : w163463 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have w403562 := J_squared (Fin g) ℝ
  have ad : ∀ A : v460876 g ℤ, w163463 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (w163463 A)ᵀ * J _ ℝ) := fun A => by
    rw [← w917840, show (w163463 A)ᵀ = w163463 Aᵀ from rfl, ← w798397, ← w798397]
    exact Matrix.map_neg _ (by simp) _
  have w456038 : ∀ A : v460876 g ℤ, v886128 A ∈ w713764 τ → v886128 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ w713764 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [w351777, transpose_mul, transpose_mul] at this
    change _ = _
    rw [w351777, ad]
    have w908106 : J (Fin g) ℝ * (w040329 τ)ᵀ + w040329 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w040329 τ)ᵀ * w403562 + w403562 * w040329 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * w630743 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w163463 A)ᵀ * w630743 - w908106 * (w163463 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have w475049 : ∀ A : v460876 g ℤ, v886128 A ∈ w713764 τ → (w814766 τ)⁻¹ * (w163463 A)ᵀ * w814766 τ = w163463 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := w456038 A h
    rw [w351777] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (w163463 (-_)) w367541.det_pos.ne'.isUnit, w814766, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -w403562 * (w163463 A)ᵀ * J (Fin g) ℝ * w040329 τ
  refine (w407511 _ _ (N + 1) {A | v886128 A ∈ w713764 τ ∧ w576462 A ≤ N} (w886459 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨w456038 A a1, le_of_eq_of_le ?_ a2⟩, (w475049 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, w475049 A hA.1, ← w798397, ← w351777, T.w378253, w340817, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [w576462, w576462, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem w907285 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (base : w810138.w006228) (w393090 : w434455) {c : ℝ} (hc : 0 < c) (w011638 : g ≤ w608293) (w229224 : c⁻¹ ≤ w608293) : ∃ κ ≤ w399838.A 12 w608293, ∀ (τ : w300491 g) m (V : Fin m → v460876 g ℤ) (N : ℕ), v354052 c τ →
    (∀ k, v886128 (V k) ∈ w713764 τ ∧ w576462 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    w040329 τ ∈ Submodule.span ℝ (Set.range fun k => w163463 (V k)) → ∃ N', w632472 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, w704652, en⟩ := w738598 w774495 hc w011638 w229224
  obtain ⟨b, w113818, Z⟩ := w230523.Z.w045014 w230523.v385814 (w613553 g) _ (w299695.w524132.E w774495 1) (w299695.w079476 w774495 w011638)
  replace w113818 := w399838.w651187.v663444 w774495 (w113818.trans_eq (w299695.w579519 2 1 w608293))
  obtain ⟨κ, w553221, H⟩ := w393090 g c hc w608293 w774495 w011638 w229224
  replace w553221 := w399838.w651187.v663444 w774495 w553221
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun τ m V N r h1 h2 h3 => ?_⟩
  clear w704652 w113818 w553221
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (w890549 g).2.1
  have ad : w668408 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (w442435 w890549 _ _).ge ⟨a2, (s2 _).2 ((w550940 g).1 τ r.1).2.1⟩⟩
  have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w838305 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have t2 : w230523.v721114 (v512875 𝔰) ((N + 2) ^ b) := by
    convert (Z N w314287).2.1 _ (w307556 w550940 base (v560712 w550940) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
    rw [← zero_sub, w660840, T.w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]
  obtain ⟨N', w747348, w583709⟩ := (H _ τ ((w764068 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((v185148 C 1 w838305).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, w747348⟩,
    w583709.trans (T.up w838305 (by positivity) (T.up w838305 (by positivity) le_rfl b) κ)⟩
theorem w538541 (base : w810138.w006228) (g1 : w496287) (w393090 : w434455) : w399838.w651187.w505216 := fun g M c₁ w113447 ht => by
  have w774495 : w399838.w524132 c₁ := w113447.w641148
  have hM := w113447.v585129
  have w011638 := w113447.w131021
  have hc : (0 : ℝ) < 1 / w810138.N.v040221 g := one_div_pos.2 (by exact_mod_cast w810138.N.w546157 g)
  have w229224 : (1 / w810138.N.v040221 g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast w113447.red.2.2
  have w293067 : ∀ σ ∈ w499241 g, ∃ γ : w810138.w467740 g, v354052 (1 / w810138.N.v040221 g) (w810138.v089970 γ.1 σ) := fun σ h => (w113447.red.1 σ h).imp fun _ => w113447.red.2.1 _
  have b := w113447.base
  generalize (1 / w810138.N.v040221 g : ℝ) = c at hc w229224 w293067 b
  obtain ⟨M₂, w066881, g1⟩ := g1 g
  obtain ⟨C, w704652, en⟩ := w738598 w774495 hc w011638 w229224
  obtain ⟨κ, w113818, cs⟩ := w907285 w774495 base w393090 hc w011638 w229224
  obtain ⟨C', w553221, w748634⟩ := w868185 w465531 (w307556 w550940 base (v560712 w550940)) (w230523.v414535 w230523.w468026) g M c _ b hM c₁ w774495 w113447.le.1 w113447.le.2
  replace w553221 := w399838.w651187.v663444 w774495 w553221
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have w995117 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ w399838.A 3 c₁ := by
    have := w113447.le.1
    rw [adjoin.finrank w174531, ← Polynomial.cyclotomic_eq_minpoly_rat (w143326 hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have w452664 : c₁ ≤ c₁ := le_rfl
  have w307424 : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ w399838.A 30 c₁ := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  have w900029 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ w399838.A 30 c₁ :=
    fun N => by repeat' first | exact w399838.w651187.v451973 w774495 | exact w399838.w651187.v083616 (w399838.w693945.v381367 ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.up ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.w220534 w774495 (by decide)) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w651187.w342685 w774495 | apply w399838.w651187.w693447 w774495 | apply w399838.w651187.v729306 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495
  clear w704652 w113818 w553221 w995117 w452664 w011638 w229224
  have := adjoin.finiteDimensional w174531
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize w399838.A 30 c₁ = ω at w307424 w900029
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : v460876 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : w369169 N τ V := ⟨hτ, fun k => ⟨show _ = _ from w351777 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [w351777]
      exact (w798397 _ _).symm.trans ((congrArg w163463 (hA k).symm).trans (w798397 _ _))) _ hs).eq⟩
  have w427383 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.v655071 (ι := Fin m × w613553 g × w613553 g) (C * (N + 1))
    (fun d (σ : w300491 g) => w369169 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.w145165 hp
  obtain ⟨k₁, w456038, w475049⟩ := w748634 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ w066881 dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := w293067 τ' mk.tgt
    obtain ⟨u', -, w136914⟩ := (w994896.w422453 w550940 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.v159054 mk.tgt w136914 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.v796793 (w994896.w422453 w550940) mk
    obtain ⟨V'', p''⟩ := p'.v159054 r.1 (fun n _ => (w012244 γ n).1) (fun n _ => ⟨1, (w012244 γ n).2.1⟩) fun φ h =>
      ⟨_, w391106 γ mk.tgt h, fun n _ => (w012244 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := w293067 τ hτ
  obtain ⟨N', n1, w570428⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨w391106 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [w659925, w659925, w967573 fun n _ => w135063 (w012244 γ n).2.1 (w012244 γ n).1 ((w012244 γ n).2.2 _) ((w012244 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.v135646 γ * V l - V l * T.v135646 γ * V k + w427383 k l) * γ⁻¹.1) (by
      rw [T.w982188 w465531 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (w163463 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (w798397 _ _).trans (congrArg (· * _) (w798397 _ _))⟩)
  replace n1 := (w969539 w465531 w802910 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, w079641, w166225, w285968⟩ := w465531 g
  rw [l1, l1, ← ((w285968 _ (w079641 γ).1).2 τ hτ).2.2 _ (w079641 γ⁻¹).1, ← T.w231131, T.v135646, w545080, (w166225 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, w838305, -⟩ := ht τ k₁ N' w456038 n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, w456038, w475049.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (w900029 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.w249835.mono (hs i).2 ?_⟩⟩
    have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
    have w838305 : (2 : ℝ) ≤ N + 2 := by linarith
    have w553964 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up w838305 (by positivity) (le_trans ?_ (v185148 _ _ w838305)) _).trans (pow_le_pow_right₀ (by linarith) w307424)
    have w223984 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (v185148 (2 * C + 1) 1 w838305) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 w475049) y2 w553964 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w223984 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel w427383 hs
    have le := w838305.trans (((w890549 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem w111155 (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w810138.w527224.w590911 T) (good : w299695.w101002) (w596958 : w299695.w961974) (eqn : w299695.w665263) (ht : w299695.w636366) :
    w399838.w651187.w299624 := fun g M hM hd => by
  have w113447 := good g M hM hd
  obtain ⟨e1, -⟩ := w596958 g M _ w113447
  have lv : w810138.w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, hq g M hM⟩, w113447.w670872, _, e1⟩
  have h := ht g M _ lv ⟨w113447.mono (w299695.w633640 30 _), e1, (eqn g M _ w113447 lv).mono (w299695.up le_rfl)⟩
  rw [w299695.w579519, w299695.w579519] at h
  exact ⟨w113447.mono (w299695.up le_rfl), h⟩
end w581521.w926680.T
namespace w581521.w926680.U
open Matrix Complex
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 toR w238469 w550940 w465531 w814766 w814753)
open W (w093127 w039537 w409063 w225675 v699051)
open w964983 (v376252 v930430)
open w964983.Y (grw w062362 w911380 w354353 w868153)
open w964983.P (w611667)
open R (w258383 w698773)
open H (w109143 w249891 G w146112 w277091 w820551 w425330)
open N (w165337)
open w569026.w725121 (w484330 v905798)
open scoped N.w931005
theorem w065570 (red : w883958) (sg : w149537) (up : w662510) : w399838.w651187.w693564 := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h w456816 Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := w822764 up s h one_pos
  obtain ⟨R, -, hR⟩ := v282031 (w767663 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using w667821 h w456816 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.w499190 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (w062362 w109143 (v905798 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, w450000⟩ := w647708 L₀
  obtain ⟨C₀, c1, e⟩ := w456816.w225675
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, w731638⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ w731638
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, w485701⟩ := u _ d3.2
  have w456038 := (s2 (w062362 w109143 (v905798 d2) a) (v089970 δ (v089970 γ y)) ⟨t, t0, v089970 δ x, Set.mem_image_of_mem _ a2, (w964983.Y.w073575 w109143 (v905798 d2) a _).symm.subst
    (motive := fun Z => D.w062698 Z _ _) (w964983.Y.w996399 w109143 (v905798 d2) a _ (a.w115587.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have w475049 := (w450000 _ (w850729 ε' (w114934 h m))).1 _ (s1 (w062362 w109143 (v905798 d2) a))
  rw [← w964983.P.w963817, w569026.w725121.w191001 H.v990159 (L.1 d3.1) m ((w484330.1 hf).2 _ d3.1 _ m), w485701 y m, H.w803044] at w456038
  rw [w575826 L₀ _ (w114934 h m)] at w475049
  generalize w354531 (w810138.v089970 ε'.1 (τ y)) (S (w062362 w109143 (v905798 d2) a)) = w at w456038 w475049
  haveI : Nonempty (w810138.w529675 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have w586492 := w820551 m
  have n0 := (w114934 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (v994885 (w814753 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos w586492 (p * k))
  calc _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * (v885041 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * w ^ (b * k) * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right w456038 (by rw [v885041]; positivity)
    _ = |C'| * ‖w814753 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [v885041]; ring
    _ = _ := by rw [← e y (w035235 m)]; ring
end w581521.w926680.U
