module

public import P.M22798
public import P.M40698
public import P.M73360
public import P.M56282
public import P.M28228
public import P.M97389
public import P.M47864
public import P.M97700
public import P.M38826
public import P.M44757
public import P.M05796
public import P.M42796
public import P.M33990
public import P.M84872
public import P.M16642

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w916253
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v476373.w238584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w167505 {w : w178017 L} {sc : w816080} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → w354910 L)
    (hc : 1 ≤ c) (hS : ∀ k, w733139 w sc c B m (S k)) (hsum : w733139 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → w979548 m (S k) (S l) = 0) (w254759 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (w690720 : 2 ≤ Fintype.card κ) (hq : w668408 w sc m q)
    (hq' : w668408 w sc m q') (w985840 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : w131897 → w778835 w.D q')
    (w975236 : κ → w131897 → w778835 w.D q) (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n)),
      w.w356504 P (w816080.depth sc m).n sc.τ E (fun k => w.w623945 1 (w975236 k)) ∧
      w.w356504 P (w816080.depth sc m).n sc.τ E' (fun _ => w.w623945 1 X) ∧
      dist ((w381257 Finset.univ fun i => w.v886128.v439092 P (w816080.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.v040221 P (w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)))
        ((w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.v886128.v439092 P (w816080.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.v040221 P (w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |w530770 (w381257 Finset.univ fun i => w.v886128.v439092 P (w816080.depth sc m).n (S i.1 i.2) (E i))
               (w.v040221 P (w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, w106278, -, -⟩ := hS k₀
  have w106157 : P ∈ w.w467740 := w106278.2.2.1.2.1 hP
  rw [w816080.w495889 hm1 hmn]
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w551961 := sc.w282656
  have he0 := sc.w126749
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w916902 : w.w809109 ^ 10 ≤ sc.T := w106278.2.2.2
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  have w360717 : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w963490 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans w360717.le
  have w578897 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have w602379 : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ w578897 (by norm_num)).trans w963490
  have w376869 : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := w005148 hT w578897 w963490 w110546 hdc w916902
  have w410287 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := w653934 w hc (hS k₀) hq' hP
  have w854262 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := w653934 w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one w404670).2 (by linarith))
    linarith [sc.w840497]
  have w951511 : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left w551961.le (by norm_num) hT
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w595136 : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have w287166 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := w854262.trans (w951511.trans (by linarith))
    rw [div_le_iff₀ w190203] at this
    linarith
  have w601551 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have w494053 : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have w725881 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q w595136
    omega
  have w189397 : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast w725881
    linarith
  have w373966 : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast w373966.ne'⟩
  obtain ⟨w882611, hU', w535100⟩ := w873539.w882159 w w601551 X w975236 hU
  have w828439 : (P : ℕ) ^ m ≤ q' := by
    have w944487 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := w410287.trans (w951511.trans (by linarith))
    rw [div_le_one w944487] at this
    exact_mod_cast this
  obtain ⟨E', w074268, hind, w513829, w515585⟩ := w417168.w763269 w w106157 (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) w828439 X w882611 hU'
  have w943216 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right w578897 (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left w410287 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ w404670 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left w943216 w551961.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ w373966]
    have := mul_le_mul_of_nonneg_left w189397 w551961.le
    linarith
  have w823203 : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left w854262 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ w404670 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left w376869 w551961.le]
  have w154369 : Loc (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => w251105 (w.v072991 1) (p.2 k) (-w883580.Field.w136914 (w.v072991 1) p.1))
  have w066180 : Loc (fun o k => w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => w251105 (w.v072991 1) (p.2 k) (-w883580.Field.w136914 (w.v072991 1) p.1))
  have w246726 : Function.Injective (fun (z : κ → w778835 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le w494053)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le w494053)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → w778835 w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul w602379 hq.2 (by positivity) w404670.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : v780494 (fun o => (fun k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ≠
      fun k j => (((w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (w375489.w438752 w w494053 X w975236 w882611 hU').trans ?_
    have w748634 : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right w602379 (by positivity)
    have h5 := w535100.trans w823203
    have w911673 : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left w551961.le (by linarith)
    linarith
  have hdy : dist (w.v040221 P (w851296 w.W fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o))
      (w.v040221 P (w851296 w.W fun o k => w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.w412318 P _ _).trans ?_
    rw [← w993584.w198344.w468100.w137782 w.W _ w246726 (fun o k => w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o)]
    exact w917322 w sc w154369 (Loc.comp' w066180 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have w795413 : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have w740289 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) w795413
  have w532384 : ∀ i : κ × (L ≃ₐ[ℚ] L), w849085 m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, w976902⟩ := hS i.1
    exact (w976902 i.2).1
  have w399561 : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, w976902⟩ := hS i.1
    exact (w976902 i.2).2.2 j μ
  have w118788 : ∀ k l τ, k ≠ l → w081091 m (S k τ) (S l τ) = 0 := by
    intro k l τ w794563
    have h0 := hdisj k l w794563
    unfold w979548 at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => w056741 _ _ _)).1 h0 τ (Finset.mem_univ _)
  have w172875 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ w794563 => by
    rw [w883580.w577445 w.w012600 (le_refl _) 
      (w920300.v476373.w874615.w945965.w268748 hc (hS k) hP τ)
      (w920300.v476373.w874615.w945965.w268748 hc (hS l) hP τ)]
    exact w118788 k l τ w794563
  have w783851 : w369767 (fun o i => E' i o) := by convert w074268.1
  have w740395 := w466250.v930172 w w106157 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) w532384 w399561 (fun i => w254759 i.1 i.2) w172875 (w063112.w949131 (w083122.w892282 w X w882611 hU')) E' w783851 hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → w778835 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.w293067 P m (i.2 • w883580.Field.w136914 (w.v072991 1) (z i.1))) w513829
  have hIp := w466250.w706410 w w106157 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) w532384 w399561 (fun i => w254759 i.1 i.2) w172875 (w063112.w949131 (w083122.w892282 w X w882611 hU')) E' w783851
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → w778835 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.w293067 P m (i.2 • w883580.Field.w136914 (w.v072991 1) (z i.1))) w513829
  refine ⟨fun i o => E' ((), i.2) o + w.w293067 P m (i.2 • w883580.Field.w136914 (w.v072991 1) (w.w425505 1 (w882611 i.1) (fun o' => -w.w623945 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := w706174 w w515585 w535100
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨w074268.1, fun α τ' => (w074268.2 α τ').trans (by linarith)⟩
  · refine (w277246 _ _ _
      (w.v040221 P (w851296 w.W fun o k => w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact w740395
    · have w870312 : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left w870312 he0.le]
  · refine (w728749 _ _ _ hIp).trans ?_
    have hnb := w342624 w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) w532384 w399561 _ w513829
    have w463900 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, w768970⟩ := sc.w694196 P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have w308160 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have w108215 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) w768970
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' w308160
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left w108215 (by positivity)
        _ ≤ sc.T := sc.w746105
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt w463900
    have w132578 : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, w527593.w166329 w]
    have w958878 : w225675 (w381257 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.w293067 P m (i.2 • w883580.Field.w136914 (w.v072991 1) (w.w425505 1 (w882611 i.1) (fun o' => -w.w623945 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← w132578]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have w941848 : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul w958878 hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end w920300.v476373.w916253
