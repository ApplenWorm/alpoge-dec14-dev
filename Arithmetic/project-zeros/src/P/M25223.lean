module
public import P.M03453
public import P.M48431
public import P.M98908
public import P.M47073
public import P.M54249
public import P.M58629
public import P.M08298
public import P.M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w172654

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

theorem w207428 {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem w203199 {T L : ℝ} (hT : 1 ≤ T) (w262360 : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have w404670 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [w207428 w404670.le, w207428 w404670.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg w404670.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add w404670 _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def w509403 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero w397086] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → sc.T ^ C * w397086 ≤ Q → zc ≤ Real.log w397086 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) → w683295 ≤ Real.log Q →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
        w369767 (fun o => (B' o, Z o)) →
          w530770 ((w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))
                   (w851296 w.A.tow058570 B') ≤
            C * w648824.v670591 sc 7 * (Fintype.card (w386538 Φ β r) : ℝ)

theorem w928659 : w509403 := by
  classical
  obtain ⟨c₁, hK1⟩ := w137839.w675028
  obtain ⟨c₂, hK2⟩ := w137839.w416897
  obtain ⟨c₃, C₃, w053404⟩ := w137839.w456891
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q w397086 _ _ _ R₀ hN hR w556976 w084730 w100591 hY w020212 w778875 w550375 w824960
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have w043364 := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have w870891 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hS : w137839.w923560 β r sc w683295 US w272274 Q := ⟨w556976, w020212, w778875, w550375, hY⟩
  have w676843 : sc.T ^ C₃ * w397086 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w857782 (le_max_left _ _))
      (Nat.cast_nonneg _)) w084730
  obtain ⟨w196975, w639965⟩ := hK1 hN hR1 w020212 w778875 J
  have hB := hK2 hN w043364 hS hR₁ hR₂ J w196975 w639965
  set sQ := w137839.w919121 β r Φ Q with w034466
  set sq := w137839.w919121 β r Φ w397086 with hsq
  have hpi : w369767 (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    v477383.w723595 (v477383.w546029 ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => w502244.Box fun _ : Unit × Fin (w021946 β r + 1) => Q)
        (fun _ => w502244.Box fun _ : Unit × Fin (w021946 β r + 1) => w397086)).symm)) _ hu
  obtain ⟨w916552, hind⟩ := (w834876 (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := w250976.1 hu
  have hsB : w369767 fun o => sQ (B' o) := v477383.w723595 (v477383.w546029 sQ) _ hB'
  obtain ⟨w470804, w611917⟩ := (w834876 (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : w369767 fun o => w961946 (B' o) (Z o) := v477383.w723595 v307400.w876560 _ hu
  set F := w851296 w.A.tow058570 B' with hF
  have w826622 : w851296 w.A.tow058570 (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold w851296
    rw [hk]
  have hFf : w381257 Finset.univ (fun α => w851296 w.A.tow058570 (fun o => sQ (B' o) α)) = F := by
    rw [w883580.w950493 w.A w611917 fun α => (w470804 α).1]
    exact w826622
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (w137839.w683382 h η β r k₀ Q w196975 α).Y fun o => w961946 (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => w851296 w.A.tow058570 (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ w816920 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have w639430 : w369767 fun o => w961946 (sQ (B' o) α) (sq (Z o) α) :=
      v477383.w723595 v307400.w876560 _ (w916552 α)
    exact ⟨((w137839.w683382 h η β r k₀ Q w196975 α).fix _ w639430).mono
        (w063112.w733382 (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => w961946 p.1 p.2),
      (w137839.w683382 h η β r k₀ Q w196975 α).mean _ w639430⟩
  have hfc : ∀ α, f α ∈ w816920 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(w866599 (w470804 α).1).mono (w063112.w733382 (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      v477383.w521421 _ (w470804 α).1⟩
  have hsplit : w530770 (w381257 Finset.univ x) F = ∑ α, w530770 (x α) (f α) := by
    rw [← hFf]
    exact w648824.w662499.w448256 hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (w386538 Φ β r) with hM
  have w726358 : 0 ≤ w648824.v670591 sc 7 := Real.rpow_nonneg (by linarith) _
  have w439291 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg (by linarith) _
  have w465220 : w530770 (w381257 Finset.univ x) F ≤ N * w648824.v670591 sc 7 := by
    rw [hsplit]
    calc ∑ α, w530770 (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), w648824.v670591 sc 7 :=
          Finset.sum_le_sum fun α _ => w053404 hN w870891 hS w824960 w676843 w100591 w196975 α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (w916552 α)
      _ = N * w648824.v670591 sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (v477383.v663963 (w137839.w919121 β r Φ Q) (v477383.w546029 (w137839.w919121 β r Φ Q))
      (w889322.v361912 fun α => w137839.w683382 h η β r k₀ Q w196975 α)).Y (fun o => w961946 (B' o) (Z o)) = w381257 Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (w903466.w366186 F
    ((w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))
    (w381257 Finset.univ x))
  rw [w044525 F, w044525 F] at habs
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have w632604 : w225675 F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, w761826 (W := w.A.tow058570) hB'.1, w369767.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have w714690 : (Q : ℝ) ≤ w272274 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := w021946 β r)
    have b : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ w857782 (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) w556976
  have w262360 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log w332728 w714690]) w550375
  have hnum := w203199 w857782 w262360 hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have w254702 : w648824.v670591 sc 6 * w225675 F ≤ w648824.v670591 sc 7 * M := by
    have ha : 0 ≤ w648824.v670591 sc 6 * w225675 F := mul_nonneg w439291 (w603083 _)
    have hb : 0 ≤ w648824.v670591 sc 7 * M := mul_nonneg w726358 (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, w632604, mul_pow]
    have h7 : 0 ≤ w648824.v670591 sc 7 ^ 2 := sq_nonneg _
    calc w648824.v670591 sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (w648824.v670591 sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * w648824.v670591 sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ w648824.v670591 sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : w225675 F * dist ((w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))
      (w381257 Finset.univ x) ≤ w648824.v670591 sc 6 * w225675 F := by
    rw [mul_comm (w648824.v670591 sc 6)]
    exact mul_le_mul_of_nonneg_left hd (w603083 _)
  have hC : 2 * (w648824.v670591 sc 7 * M) ≤ max C₃ 2 * w648824.v670591 sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg w726358 (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * w648824.v670591 sc 7 ≤ w648824.v670591 sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM w726358
  linarith [habs.2]

end w920300.v468098.w172654
