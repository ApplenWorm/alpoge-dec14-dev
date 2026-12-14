import P.M04322
import P.M36237
import P.M59104
import P.M28334
import P.M64580

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w228282.w205746 (w161593 v558972 w793557)
open w810138.w250134 (w497977)
variable {g r M : ℕ}

theorem w387092 : w580425.w648139 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, w841755, gc⟩, -, w731638, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM w069117 r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM w069117
  have B := w841755 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.w670872 σ (by
    rw [w810138.w954241.w317357, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : w467740 (g + r), w419489 ε ∧ w217070 (2 * M) (w769232 ε.1) 1 ∧ v089970 γ.1 T₁ = v089970 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.w602365 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, w954241.w228789 a, (w954241.w680580 _ _).symm⟩
  have w066881 : w219914 σ T (v089970 ε.1 T₁) fun N => ε.1 * u N := ((w731638 g r).1 _ _ _ _ m).2.1 _ _ _
    ((w731638 g r).2 ε e0 (w047994.w628060 (G.w441847.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ w066881⟩

theorem w228563 (w747348 : w971503) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {N : ℕ} (hN : 0 < N) (x : w613553 g → ℤ) (m : Fin r → ℤ) :
    w161593 T (w230523.v099498 N x) m = v956908 T fun i => ((v504839 x + up (-(N : ℤ) • m) : v574918 (g + r)) i : ℚ) / N := by
  have w314287 : (N : ℚ) ≠ 0 := by positivity
  have := ((w747348 g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (v956908 T) (w220369 (fun i => by simp [w694113, up]) (fun i => by simp [w694113, up])
    (fun i => by simp [w694113, up]) fun i => ?_))
  simp [w694113, up]; field_simp

theorem w267335 {q : ℕ} (hq : 0 < q) (N : ℕ) (T : w300491 (g + r)) (a : v574918 (g + r)) :
    (v956908 T fun i => (a i : ℚ) / N) = v956908 T fun i => (((q : ℤ) • a : v574918 (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem w703791 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : w529675 g M) {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (n0 : w228282.co M T (none, c₀) ≠ 0) (o : w570889 r) (m : v574918 g) : ∃ c : w529675 g M, w810138.w527224.w263970 m c ∧ w228282.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := w175446 w954241.w427287 (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (w454046 o) + (M : ℤ) • v504839 m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : w529675 g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.w443008 ((-(4 * (M * (1 : ℕ))) : ℤ) • up (w454046 o) + (4 * (1 : ℕ) : ℤ) • v504839 fun i => ((c' i : ℕ) : ℤ)) k
  rw [w272772 hM one_pos, F.v343061, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← w099160, ← w846032]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem w224524 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : w529675 g M) {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (n0 : w228282.co M T (none, c₀) ≠ 0) : ∃ U, w161086 U ∧ ∀ c ∈ U, w228282.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => w703791 h4 hM c₀ hT n0 none (v229546 e)
  refine ⟨Finset.univ.filter fun c => w228282.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (w703791 h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : v229546 e i - v229546 e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [v229546] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : v229546 (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [v229546]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem w304041 {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : w793557 ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem w915087 : w205746.w868029 := by
  rintro ⟨-, -, -, -, -, ⟨-, w747348, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := v536558 w954241.w427287 tr
  refine ⟨(Fintype.card (w613553 g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((w747348 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × w247873 g r M × w247873 g r M => ν (![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2)
  obtain ⟨R, w316332⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2) := ⟨_, rfl⟩
  rw [← w316332] at hR
  have w575353 : ∀ a b, ν (w228282.co M T a / w228282.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := w575353 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [w022064, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have w702372 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (w613553 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, w123882 w702372, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (w304041 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (w175446 w954241.w427287 w702372 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [w099160, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => w575353 _ _)
    ((w224524 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.v343061, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (w575353 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (v504839 x + up (-(N : ℤ) • m))) n (w065923 M (by
      simp only [Pi.smul_apply, Pi.add_apply, w944026, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [w202543 hM, w954241.w473528, ← w267335 four_pos, ← w228563 w747348 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (w613553 g → Fin 2))))).trans ?_))
  rw [w316332, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × w247873 g r M × w247873 g r M => ν ((![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def w514042 {K : ℕ} (d : w613553 (g + r) × w613553 (g + r) → Fin K) (a : v574918 (g + r)) : v574918 (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem w205319 {K : ℕ} (K0 : 0 < K) {A : v460876 (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : w613553 (g + r) × w613553 (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - w514042 d a i) ∧ w954241.v665522 (A *ᵥ a) = w954241.v665522 (w514042 d a) := by
  have w277002 : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (w277002 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (w954241.w482830 row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [w514042]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (w954241.w482830 row a) j⟩
  · refine w292825.w907084 (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (w277002 _)]
    exact Int.dvd_self_sub_emod

theorem w292149 : w205746.w365941 := by
  rintro ⟨-, -, -, -, -, ⟨-, w747348, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((w497977.const 2).mul (w497977.v011996.pow 2)).mul (((w497977.const 2).mul (((w497977.const M).mul w497977.v011996).pow 2)).pow
    (Fintype.card (w613553 (g + r) × w613553 (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have w702372 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := w292825.w922891 p2
  let s : v574918 (g + r) → ℂ := fun a => v956908 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := w529675 g M × (w613553 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → v574918 (g + r) := fun p => (M : ℤ) • (v504839 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → v574918 (g + r) := fun p => (N : ℤ) • w954241.w641847 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := w230523.v414535 w230523.w468026 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (w613553 (g + r) × w613553 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (w514042 d.2 (a₁ p)) / s (w514042 d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := w205319 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (w514042 d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (w954241.w118672 hT.1 w702372 (hd a).1 (hd a).2))
    obtain ⟨i, hi, w070244⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact w070244
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have w277002 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : w613553 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (w277002 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (w277002 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((w747348 g r).1 T hT).2.2.2 M (none, c₀)).2, w228563 w747348 hT hN, w954241.w210605 hM, w267335 hN M, mul_comm N,
      w954241.w118672 hT.1 hN (b := v504839 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨v504839 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          w846032, w099160]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), w267335 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end w228282.w642562.K
