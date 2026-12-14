import P.M47350
import P.M92028
import P.M57996
import P.M17474
import P.M52192
import P.M32496
import P.M14486
import P.M50828
import P.M64650
import P.M31547
import P.M87296
import P.M06889
import P.M67527

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138 w810138.w645496 w810138.w645496.T IntermediateField
open W (w134706 v413262)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : w300491 g} {V : Fin m → v460876 g ℤ}

structure w369169 (N : ℕ) (τ : w300491 g) (V : Fin m → v460876 g ℤ) : Prop where
  pt : τ ∈ w499241 g
  en : ∀ k, v886128 (V k) ∈ w713764 τ ∧ w576462 (V k) ≤ N
  ce : ∀ A : v460876 g ℤ, (∀ k, A * V k = V k * A) → v886128 A ∈ w713764 τ

theorem w659925 (x : v460876 g ℤ) : w576462 x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [w576462, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem w369169.v159054 (h : w369169 N τ V) (h' : τ' ∈ w499241 g) {u u' : ℕ → v460876 g ℤ} (w136914 : ∀ n, 0 < n → w217070 n (u' n * u n) 1)
    (w222759 : ∀ n, 0 < n → ∃ k : ℤ, w217070 n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (w265582 : ∀ φ, v886128 φ ∈ w713764 τ → ∃ ψ, v886128 ψ ∈ w713764 τ' ∧ ∀ n, 0 < n → w217070 n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → v460876 g ℤ, w369169 N τ' V' := by
  classical
  choose V' v1 v2 using fun k => w265582 _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (w230523.w450000 (w613553 g)).2 (w713764 τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [w659925, w659925, w967573 fun n n0 => w135063 (w222759 n n0).choose_spec (w136914 n n0) (v2 k n n0) (v2 k n n0)]
  have w475049 : ∀ (t A : v460876 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [w395971, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (w230523.w450000 (w613553 g)).1 (Finset.univ.image fun p : Fin m × w613553 g × w613553 g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, w475049] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.w343131.2 ?_ : w217070 (e * n) _ _) p.2.1 p.2.2
    have w630743 := T.w343131.1 (w136914 _ hp)
    have w030712 := T.w343131.1 (v2 p.1 _ hp)
    have w437510 := congrArg (v040221 (e * n)) (hA p.1)
    simp only [map_mul, map_one] at w630743 w030712 w437510 ⊢
    have w367541 := mul_eq_one_comm.1 w630743
    generalize v040221 (e * n) (u _) = a, v040221 (e * n) (u' _) = a', v040221 (e * n) (V _) = s, v040221 (e * n) (V' _) = s',
      v040221 (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← w030712, ← mul_assoc, w630743, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * w367541 * b - b * w367541 * s' - w437510) * a
  obtain ⟨ψ, w087246, w105579⟩ := w265582 A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, w087246, T.w343131.2 ?_⟩
  have f2 := w460726 (w105579 _ hp)
  have w207706 := w460726 (w136914 _ hp)
  replace a2 := T.w343131.1 a2
  simp only [T.w343131, map_mul, map_one] at f2 w207706 a2
  rw [← mul_one (v040221 n ψ), ← mul_eq_one_comm.1 w207706, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 w207706,
    one_mul, mul_assoc, mul_eq_one_comm.1 w207706, mul_one]

theorem w391106 (γ : w810138.w467740 g) (hτ : τ ∈ w499241 g) {φ : v460876 g ℤ} (h : v886128 φ ∈ w713764 τ) : v886128 (γ.1 * φ * γ⁻¹.1) ∈ w713764 (w810138.v089970 γ.1 τ) := by
  change _ = _ at h ⊢
  rw [w351777] at h ⊢
  rw [T.w982188 w465531 γ hτ, w798397, w798397]
  linear_combination (norm := noncomm_ring) w163463 γ.1 * (w040329 τ * w009280 γ * w163463 φ - w163463 φ * w009280 γ * w040329 τ + h) * w163463 γ⁻¹.1
theorem w012244 (γ : w810138.w467740 g) (n : ℕ) : w217070 n (γ⁻¹.1 * γ.1) 1 ∧ w217070 n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, w217070 n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.w343131.2 (by rw [T.v135646]), T.w343131.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.w343131.2 (by rw [mul_assoc _ _ γ.1, T.v135646, mul_one])⟩

theorem w369169.w145165 (h : w369169 N τ V) (h' : w369169 N τ' V) : τ' = τ := by
  obtain ⟨𝔷, w617143, w020316⟩ := (w890549 g).2.2.2.1 (Set.range fun k => v886128 (V k))
  obtain ⟨w630743, -, w367541, -⟩ := (w550940 g).1 τ h.pt
  obtain ⟨w030712, -, w437510, -⟩ := (w550940 g).1 τ' h'.pt
  have k := w618419 (𝔩 := 𝔷) (Z := w040329 τ) (Y := w040329 τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.v563462 A
    refine ((w713764 τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.w423111 ?_)
    rw [T.w231131, T.w231131, e1, smul_mul_assoc, mul_smul_comm, (w617143 A).1 hA _ ⟨k, rfl⟩])
    ((w020316 _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (w550940 g).2.1 h'.pt h.pt ((w367541.add w437510).isUnit.mul_left_cancel ?_)
  rw [w814766, w814766]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w630743 - w030712 - k)

theorem w536605 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : w300491 g) (A : v460876 g ℤ) (N : ℕ), v354052 c τ → v886128 A ∈ w713764 τ → w576462 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', w886459⟩ := w314442 g c hc
  obtain ⟨C, w407511⟩ := w081541 (w613553 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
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

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : w040329 τ ∈ Submodule.span ℝ (Set.range fun k => w163463 (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => v886128 (V k)) ∧ w040329 τ ∈ w810138.w398963 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => v886128 (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => v886128 (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.w231131 _ _).symm.trans ((congrArg v886128 (hV k l)).trans
      (T.w231131 _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (w351777 (V k)).symm (w990276 (Submodule.subset_span ⟨k, rfl⟩))

theorem w599384 (base : w810138.w006228) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : w300491 g) m (V : Fin m → v460876 g ℤ) (N : ℕ), v354052 c τ →
    (∀ k, v886128 (V k) ∈ w713764 τ ∧ w576462 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    w040329 τ ∈ Submodule.span ℝ (Set.range fun k => w163463 (V k)) → ∃ N', w632472 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := w536605 g hc
  obtain ⟨b, Z⟩ := w230523.Z.w020316 w230523.v385814 w230523.Z.w617143 (w613553 g)
  obtain ⟨κ, H⟩ := w393090 w085930 (w780352 w550940 w495906 w085930 w449285 w650836 w314442 w081541) w230523.Z.w617143 g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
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

theorem w874109 (base : w810138.w006228) (w293067 : w810138.w883958) (g1 : w496287) (ht : w645496.w527224) : w433464 := fun g => by
  obtain ⟨c, hc, w293067⟩ := w293067 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, w066881, g1⟩ := g1 g
  obtain ⟨C, en⟩ := w536605 g hc
  obtain ⟨κ, cs⟩ := w599384 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', w748634⟩ := w748634 w465531 (w307556 w550940 base (v560712 w550940)) (w230523.v414535 w230523.w468026) g M c 𝒯 b hM
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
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
  · refine ⟨Function.ne_iff.2 (w693858 b hτ), s, s0, fun i => W.w249835.mono (hs i).2 ?_⟩
    have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
    have w838305 : (2 : ℝ) ≤ N + 2 := by linarith
    have w553964 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up w838305 (by positivity) (le_trans ?_ (v185148 _ _ w838305)) _
    have w223984 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (v185148 (2 * C + 1) 1 w838305) _)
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

end w581521.w926680.T
