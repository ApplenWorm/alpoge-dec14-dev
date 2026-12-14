import P.M59598
import P.M72275
import P.M74978

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w390542 (h3 : w556393) (w731638 : w035968) (w450000 : w230523.v436134) {σ} {τ₁ τ₁' : w300491 g} {v} (m₁ : w180751 σ τ₁ τ₁' v) {t : v460876 g ℤ}
    (p : w290982 ⊤ t τ₁) (hs : w238469 t) : ∃ t', w238469 t' ∧ w290982 ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, w573381⟩ := (w731638 g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, w550517⟩ := v796793 w731638 m₁ (p.2 _ p.1 rfl)
  have w674330 : ∀ N, 0 < N → v040221 N (v' N) * v040221 N (v N) = 1 := fun N hN => by
    rw [← map_mul, w343131.1 (w573381 N hN), map_one]
  have w399631 := fun N hN => mul_eq_one_comm.1 (w674330 N hN)
  have w548892 := fun N hN => w343131.1 (w550517 N hN)
  simp only [map_mul] at w548892
  have w905775 : v743419 v' (v512875 ⊤) (v512875 ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, w343131.2 (by
    simp only [map_mul, mul_assoc, w399631 N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (w120770 (w573381 _ (Nat.succ_pos _))
      (w550517 _ (Nat.succ_pos _)) (w343131.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : v460876 g ℤ, v040221 n.succ Aᵀ = (v040221 n.succ A)ᵀ := fun _ => rfl
    have w271445 := congrArg (v040221 n.succ) hs
    have w367541 := w399631 _ n.succ_pos
    have w030712 := w548892 _ n.succ_pos
    have w437510 := congrArg transpose w367541
    have w908106 := congrArg transpose w030712
    rw [← sub_zero (_ + _)]
    refine w343131.2 ?_ i j
    simp only [w343131, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk w271445 w437510 w908106 ⊢
    generalize v040221 _ (v _) = a, v040221 _ (v' _) = a', v040221 _ t = s, v040221 _ t' = s', v040221 _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← w908106, ← mul_assoc, mul_assoc _ s', ← w030712, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, w271445, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← w367541]
    nth_rw 1 [w367541, ← w437510]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := v563462 A
    refine ((w713764 τ₁').smul_mem_iff hc).1 (e1 ▸ (w450000 (w613553 g)).2 (w713764 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := w305471 h3 w450000 ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := w905775 _ hp A' trivial
    obtain ⟨A₀, n1, w570428, w074350⟩ := H N B hB (by
      have w694113 := congrArg (v040221 (e * N)) (w423111 (A := A' * t') (B := t' * A') (by
        rw [w231131, w231131, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have w630743 := w674330 _ hp
      have w367541 := w399631 _ hp
      have w030712 := w548892 _ hp
      simp only [w343131, map_mul] at e2 w694113 ⊢
      generalize v040221 (e * N) (v _) = a, v040221 (e * N) (v' _) = a', v040221 (e * N) t = s, v040221 (e * N) t' = s',
        v040221 (e * N) B = b, v040221 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, w630743, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← w030712, ← mul_assoc, w630743, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * w367541 * b' - b' * w367541 * s' - w694113) * a)
    obtain ⟨ψ, w087246, w105579⟩ := v796793 w731638 m₁ (p.2 _ n1 (by rw [← w231131, w570428, w231131]))
    refine ⟨ψ, w087246, w343131.2 ?_⟩
    have f1 := w460726 e2
    have f2 := w460726 (w105579 _ hp)
    have w207706 := w460726 (w573381 _ hp)
    simp only [w343131, map_mul, map_one] at f1 f2 w207706 w074350
    rw [← one_mul (v040221 N A'), ← mul_eq_one_comm.1 w207706, mul_assoc, f1, w074350, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 w207706, mul_one]
  · rw [map_mul, map_mul, ← mul_one (v040221 _ t'), ← w399631 _ (Nat.succ_pos _), ← mul_assoc (v040221 _ t'),
      ← w548892 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, w674330 _ (Nat.succ_pos _), one_mul]

theorem w027684 {t : v460876 g ℤ} : w238469 (w163463 t) ↔ w238469 t := by
  rw [w238469, w238469, ← w454808, ← w851439, w351777, show (w163463 t)ᵀ = w163463 tᵀ from rfl, ← w798397, ← w798397, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [w163463, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem w314964 (A : v460876 g ℤ) : (w163463 A * w163463 A).trace = (A * A).trace := by
  rw [← w798397, ← w351777, w378253, w340817, Rat.cast_intCast]

def v532100 (t : v460876 g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem w395081 {t : v460876 g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : w230523.v721114 (v512875 (v532100 (v886128 t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem w789788 (h1 : v804937) {W : v460876 g ℝ} {τ : w300491 g} (s : w238469 W) (f : w527443 W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : w613553 g}
    (w456038 : ((D • single j i 1 - W) * w040329 τ).trace = 0) (w303567 : ∀ a c, |W a c| ≤ b) :
    |w040329 τ i j| ≤ Fintype.card (w613553 g) + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (b * b)) := by
  have w475049 := w345936 h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at w456038
  rw [← w456038, abs_mul, abs_of_pos (one_pos.trans_le hD)] at w475049
  have w824431 : |(W * W).trace| ≤ Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      w056784.w675311.w954770 w303567 w303567 a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (w040329 τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (w040329 τ i j)]

theorem w221600 {R d N : ℕ} (hR : w299695.w524132 R) (h : d ≤ w299695.E 9 R) (h' : (N : ℝ) ≤ w299695.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ w299695.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (w299695.w117147 (k := 16) hR (by have := w299695.w633640 16 R; have := w299695.up (k := 16) h; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem w449559 {M R : ℕ} (G : w299695.w767388 g M R) : ∀ t : v460876 g ℤ, ∀ τ ∈ w499241 g, w238469 t → w290982 ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : w467740 g) (t' : v460876 g ℤ),
      v354052 (1 / N.v040221 g) (v089970 γ.1 τ) ∧ w238469 t' ∧ w290982 ⊤ t' (v089970 γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ w299695.E 8 R := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, hcR, B, red, -⟩ := w299695.w222199 G
  obtain ⟨c', w704652, c1, w886459⟩ := w614009 g c c0 R hR hκ hcR
  obtain ⟨C, w113818, w407511⟩ := w539297 (κ := w613553 g) c1 (hR.E 2) (w299695.up (w299695.w079476 hR hκ)) w704652
  rw [w299695.w579519] at w113818
  rw [← w382967]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := w307655 f.hL2 (γ := γ) (w431854 := ⊤) (fun _ => Iff.rfl) h p
    have s' : w238469 (w163463 (γ.1 * t * γ⁻¹.1)) := by rw [w798397, w798397]; exact w745746 γ (w027684.2 hs)
    refine ⟨γ, _, r, w027684.1 s', p', fun i j => (w407511 _ _ _ (-1) (R + 1) (w886459 _ r).1 (by positivity) ?_ ?_ i j).trans
      (w299695.w839805 (k := 7) hR (w299695.w956890 w113818) (by positivity) (by have := w299695.w633640 7 R; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))⟩
    · have := p'.2 _ trivial rfl
      rw [w351777] at this
      rw [w238469] at s'
      rw [w814766, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * w040329 (v089970 γ.1 τ) - J (Fin g) ℝ * this
    · rw [w314964, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, v135646, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, v135646, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem w198383 {M R : ℕ} (G : w299695.w767388 g M R) {t : v460876 g ℤ} {τ : w300491 g} (h : τ ∈ w499241 g)
    (hs : w238469 t) (p : w290982 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, w231743 M k τ ∧ Module.finrank ℚ k ≤ w299695.E 9 R := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := w299695.w222199 G
  have hM := G.w441847.1
  have d1 := w926195.w562538 f.w831488 f.w587991 (w926195.hD1 f.w831488)
  have w393090 := w023656 f.w327293 (w983441 f.w831488 f.w327293)
  have mv := w449559 f G
  obtain ⟨S, S1, w649985⟩ := v655071 (w299695.E 8 R) (fun (d : w613553 g × w613553 g → ℤ) (q : w300491 g) =>
    q ∈ w499241 g ∧ w290982 ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, w617143, w020316⟩ := (f.w229907 g).2.2.2.1 {v886128 (of fun i j => d (i, j))}
      exact w324158 f.w831488 b.1 a.1 (w618419 (fun A hA => b.2.2 A trivial ((w617143 A).1 hA _ rfl))
        ((w020316 _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, w553221, w748634⟩ := w868185 f.hL2 d1 (w926195.w203289 w926195.w821773) g M c _ B hM R hR G.le.1 G.le.2
  have z := w143326 hM
  have w174531 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, w674330, w399631⟩ := w748634 τ _ S (IntermediateField.adjoin.finiteDimensional w174531)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.w670872 σ τ h
      obtain ⟨t', a1, a2, a3⟩ := w390542 f.w643367 f.w820179 (w926195.hK0 w926195.hR1) m p hs
      obtain ⟨γ, t'', r, -, w747348, w583709⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, w649985 (fun q => t'' q.1 q.2) _ (fun q => w583709 _ _) ⟨r.1, w747348⟩⟩
  rw [IntermediateField.adjoin.finrank w174531, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at w399631
  replace w399631 := (w399631.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (w299695.v791119 (k := 8) hR (by
    have := le_refl (w299695.E 8 R); have := w299695.w718892 8 G.le.1; have := w299695.up (k := 8) w553221; have := w299695.up (k := 8) (w299695.w302924 hR hκ); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  exact ⟨k, w674330, w399631⟩

theorem w932725 {M R : ℕ} (G : w299695.w767388 g M R) (H : w299695.w587303 g M R) {t : v460876 g ℤ} {τ : w300491 g} (h : τ ∈ w499241 g)
    (hs : w238469 t) (p : w290982 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, w231743 M k τ ∧ Module.finrank ℚ k ≤ w299695.E 9 R ∧ v489348 M k τ (w299695.E 17 R) := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, hcR, B, red, -⟩ := w299695.w222199 G
  have hM := G.w441847.1
  have d1 := w926195.w562538 f.w831488 f.w587991 (w926195.hD1 f.w831488)
  have w393090 := w023656 f.w327293 (w983441 f.w831488 f.w327293)
  have mv := w449559 f G
  rw [← w382967] at mv
  obtain ⟨k, w674330, w399631⟩ := w198383 f G h hs p hY
  refine ⟨k, w674330, w399631, ?_⟩
  obtain ⟨γ, t', r, w277002, w747348, w583709⟩ := mv t τ h hs p hY
  obtain ⟨κ, w995117, w554437⟩ := w393090 g c c0 R hR hκ hcR
  obtain ⟨a, w452664, cn⟩ := w208702 f.w831488 f.w643367 f.w229907 d1 w414233 w393090 c0 hR hκ hcR
  have m0 : v886128 t' ∈ v532100 (v886128 t') := Submodule.mem_span_singleton_self _
  have sq : w238469 (v886128 t') := by
    have := congrArg v886128 w277002
    rwa [w415556, w231131, w231131, w851439, show v886128 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : w496948 (v532100 (v886128 t')) (v089970 γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [w747348.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, w838305⟩ := (w554437 _ _ n0).2 _ (Nat.cast_nonneg _) (w395081 w583709)
  obtain ⟨𝔶, D, w223984, y2, w501625, w822701, w372155⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, w617143, w020316, w209388, w574720, w251368⟩ := cn _ _ D _ le_rfl r w223984 w822701
  have q := ((f.w643367 g).2.2 𝔶).2.1
  have w085426 : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => w020316 A ((q A).1 (w501625 _ (w778110 w617143.2.1 (w990276 hA)) fun B hB => by
    rw [← w229953, ← w229953, w020316 B ((q B).1 (w501625 _ (w778110 n0.2.1 (w990276 hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← w229953, ← w229953, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := w209388 _ ((f.w831488 g).1 _ r.1).2.1 fun A hA => w747348.2 A trivial (y2 _ m0 A hA).symm
  have w969539 := w926195.w394784 f.hL2 f.w828501 g
  have w514551 := ((w969539 γ τ).2 M c _ k B hM w674330).1
  replace w838305 := w838305.trans (w299695.w117147 (k := 13) hR (by have := w299695.up (k := 13) (le_refl (w299695.E 8 R)); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  replace w372155 := w372155.trans (w299695.w117147 (k := 14) hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  replace w251368 := w251368.trans (w299695.w117147 (k := 15) hR (by have := w299695.up (k := 15) w452664; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  obtain ⟨w512593, s, s0, hs⟩ | ⟨𝔫, -, n1, w570428, w074350, -⟩ := H _ k N w514551 ⟨𝔷, ⟨⟨r.1, w617143.2.1, ad⟩, fun A hA B hB => by
    rw [w085426 A hA B hB, sub_self]; exact zero_mem _⟩, w574720⟩
  · refine w303234 f.hL2 γ h ▸ ((w969539 γ⁻¹ _).2 M c _ k B hM w514551).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (w221600 hR w399631 w251368))⟩⟩
  · have := w074350.trans (((f.w229907 g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (w570428 hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (w085426 x (this hx) y (this hy))

theorem w375495 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : w299695.w524132 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : w300491 g}
    (a3 : w668408 𝔩 τ) (r' : v354052 c τ) {D : ℕ} (e : v699124 (v512875 𝔩) D) (e' : (D : ℝ) ≤ w299695.E 17 R)
    (p' : ∀ A ∈ 𝔩, w040329 τ * toR A = toR A * w040329 τ) (i j) : |w040329 τ i j| ≤ w299695.E 21 R := by
  obtain ⟨u, u1, w780697⟩ := w983441 f.w831488 f.w327293 g c R hR hκ c0 hcR 𝔩 _ D r' ((f.w624923 g _).2.1 _ a3).1 e
  obtain ⟨w991243, u4⟩ := w780697 (single j i 1)
  have w456038 := w947194 (Z := toR _) (fun A hA => by rw [← w229953, w378253, u4 A hA, Rat.cast_zero]) a3.2.2
  have w303567 : ∀ a b, |toR (v886128 (v987712 u (single j i 1))) a b| ≤ w299695.E 12 R * D ^ 2 := fun a b => by
    rw [w351777, w163463, Matrix.map_apply]; rw [show v987712 u (single j i 1) a b = _ from w609482 u (a, b) (j, i)]; exact u1 _ _
  rw [w461544, w310661, Rat.cast_natCast, show toR (v886128 (single j i 1)) = single j i 1 by
    ext; simp only [toR, v886128, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at w456038
  refine (w789788 f.w831488 (w778110 a3.2.1 (w990276 w991243)) ⟨r'.1, p' _ w991243⟩
    (Nat.one_le_cast.2 e.1) w456038 w303567).trans (w299695.w117147 (k := 20) hR ?_)
  replace e' := w299695.w956890 (k := 20) e'
  have w553221 := w299695.up (k := 20) (le_refl (w299695.E 12 R))
  have io := w299695.up (k := 20) (w299695.w079476 hR hκ)
  clear * - e' w553221 io
  generalize w299695.E 12 R = x, w299695.E 20 R = y, Fintype.card (w613553 g) = z at *
  repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775

theorem v929462 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : w299695.w524132 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : w300491 g}
    (h : w668408 𝔥 τ) (r : v354052 c τ) (w942729 : w230523.v721114 (v512875 𝔥) R) : ∃ τ₁, w668408 𝔥 τ₁ ∧ ∀ γ : w467740 g,
      v354052 c (v089970 γ.1 τ₁) → ∀ i j, |w040329 (v089970 γ.1 τ₁) i j| ≤ w299695.E 21 R := by
  have w697152 := w983441 f.w831488 f.w327293 g c R hR hκ c0 hcR
  obtain ⟨κ, w704652, w393090⟩ := w023656 f.w327293 (w983441 f.w831488 f.w327293) g c c0 R hR hκ hcR
  obtain ⟨b, w113818, Z⟩ := w414233 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w113818
  have w553221 := le_refl (w299695.E 12 R)
  have n := ((f.w624923 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (w393090 𝔥 τ n).2 _ (Nat.cast_nonneg _) w942729
  replace d' := d'.trans (w299695.w117147 (k := 13) hR (by have := w299695.w633640 13 R; clear * - this w704652; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  obtain ⟨v, v1, v2⟩ := w697152 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := v379739 f.w831488 f.w643367 f.w327293 f.w362824 f.w566668 f.w688367 f.w847376 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((v987712 v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ w299695.E 15 R := fun i j => by
    rw [v987712, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (w299695.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact w299695.w117147 (k := 14) hR (by clear * - d' w553221 hR hκ; have := w299695.up (k := 14) w553221; have := w299695.up (k := 14) (w299695.w302924 hR hκ); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  generalize v987712 v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, w617143, w020316⟩ := (f.w229907 g).2.2.2.1 (v512875 (v532100 (v886128 t)))
  have m0 : v886128 t ∈ v532100 (v886128 t) := Submodule.mem_span_singleton_self _
  have a1 : w040329 τ₁ ∈ w398963 𝔥 := sub_add_cancel (w040329 τ₁) (w040329 τ) ▸ add_mem w.2 h.2.2
  have a2 : w668408 (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (w442435 f.w229907 _ _).ge ⟨a1, (w020316 _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : w230523.v721114 (v512875 𝔷) ((w299695.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (w299695.E 15 R))).2.2 (v532100 (v886128 t)).toSubmodule ⊥ (w395081 ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (w617143 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (w299695.E 15 R + 2 : ℝ) ^ b ≤ w299695.E 16 R :=
    w299695.w117147 (k := 15) hR (by clear * - w113818; have := le_refl (w299695.E 15 R); have := w299695.up (k := 15) w113818; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  have w624511 := ((Z _ (Nat.cast_nonneg (w299695.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (w299695.w633640 16 R)) w942729)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (w393090 _ τ₁ ((f.w624923 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) w624511
  replace e' := e'.trans (w299695.w117147 (k := 16) hR (by clear * - w704652 w113818; have := le_refl (w299695.E 16 R); have := w299695.up (k := 16) w704652; have := w299695.up (k := 16) w113818; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨w747348, -, w583709⟩ := f.w828501 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, w391106⟩ := w747348 (𝔥 ⊓ 𝔷)
  have a3 := ((w583709 _ _ w391106).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : v886128 (0 : v460876 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (w307655 f.hL2 w391106 (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((w617143 A).1 hA.2 _ m0)⟩).2
  exact w375495 f c0 hR hκ hcR a3 r' ((w583709 _ _ w391106).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end w810138.w645496.T
