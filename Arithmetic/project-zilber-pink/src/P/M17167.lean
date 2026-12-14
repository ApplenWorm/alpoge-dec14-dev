module
public import P.M41901
public import P.M70148
public import P.M59124
public import P.M72782
public import P.M24572
public import P.M56604

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w074066

set_option maxHeartbeats 800000 in
theorem w059315 (hW : Nonempty w178017) (hH : w416668) (w144644 : w796216) (hC : w354439)
    (hR : w327258) :
    ∃ c c' w879939 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : w752184 c c' w879939 cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            w873176 (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, w005232⟩ := w144644
  obtain ⟨w879939, hineq⟩ := w564037 hH hC hR
  obtain ⟨cH, w365556⟩ := w334618 hH
  refine ⟨c, c', w879939, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, w785716, iA, w563421, F, w568087, w532320, hkle, w199864, w953022, w700477, w627908, h1, h0, w050955, w115941, w172889, hFa, w908669,
    w261015, hsum, hn, w844735⟩ := w005232 w m P.ℓ P.sc P.sc₁ P.g P.L P.w507635 P.w698387 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.w272391 P.w038052 P.w003863 P.w740741 P.w358998 P.w551512 P.w449399 P.w562556 P.w127995
  clear w005232
  have w304552 : (2 : ℝ) ≤ m := P.w698387.trans P.w740741
  have hm0 : (0 : ℝ) < m := by linarith only [w304552]
  have hβ := P.g.w751549
  have hη := P.g.w890138
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w171211 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have w423175 : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have w094685 : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have w273856 : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ w094685 h
  have w912812 : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.w987983
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with w499597
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with w012822
  have w978798 : 2 ≤ vr := P.w406701
  set j₀ := β * vr with w095346
  set wd := j₀ * (m : ℝ) ^ c with w721472
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have w807260 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨w430843, hgq⟩ : ∃ w430843 : ℕ → ℕ, ∀ n, w430843 n + 1 = (P.q₀ : ℕ) ^ (n + P.w375572 + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.w375572 + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have w713750 : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have w430232 : w386538 cH P.sc₁ P.g P.T' := by
    have h := P.w795916; unfold w386538 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have w817069 : ∀ α, Nonempty (w.w514595 P.sc₁ (w430843 (w785716 α).n + 1) (P.g.w771401 (iA α) (w563421 α))) := by
    intro α
    have hb := w700477 α
    rw [← P.g.w858808 hb.2.2.2.2.2]
    refine w365556 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.w146888) (by rw [P.e₁]; exact P.w813536) w430232
      (by rw [P.G₁]; exact P.w668008) (by rw [P.τ₁]; exact P.w129711) (by rw [P.τ₁]; exact P.w350539) _ _
      (v088177.w984150 _ (fun i => ?_)) (v088177.w744601 _) (v088177.w269961 _) ?_ ?_
    · rw [P.n₁]; unfold w566519.w368565; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.w347380.trans (w273856 _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (w273856 _ _ (by have := P.w354613; omega)).trans w912812
  have hJB : ∀ α, Nonempty (w.w514595 P.sc ((P.q₀ : ℕ) ^ P.k) ((w785716 α).w114037 (iA α))) := by
    intro α
    have hb := w700477 α
    rw [← (w785716 α).w469412 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine w365556 w P.sc P.g P.T' P.w146888 P.w813536 P.w795916 P.w668008 P.w129711 P.w350539 _ _
      (v088177.w984150 _ (fun i => ?_)) (v088177.w744601 _) (v088177.w269961 _) ?_ ?_
    · rw [P.n_eq]; unfold v298554.w924992 v298554.w721853; dsimp only
      have := (w785716 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold v298554.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.w455031
    · push_cast; exact w912812
  have w412579 := fun α => (w817069 α).some
  have JB := fun α => (hJB α).some
  have w939040 : ∀ α, (↑(w430843 (w785716 α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((w785716 α).n + P.w375572 + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨w239323, w982678⟩ := w844735 ((P.q₀ : ℕ) ^ P.k) w430843 (by push_cast; exact P.w248289)
    (by push_cast; rw [Real.log_pow]; exact P.w388802)
    (fun α => by
      have hb := w700477 α
      obtain ⟨hA1, hA2⟩ := P.w467997 (w785716 α).n hb.2.2.1
      refine ⟨by rw [w939040]; exact hA1, ?_, by rw [w939040]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.w354613; omega)) w412579 JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.w562556
  have htA : ∀ α, w563421 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (w563421 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := w627908 α
    linarith only [h2, h3, h4, htop, ha0]
  have w757985 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [w012822, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.w755441
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have w685229 : 4 * j₀ ≤ a := by
    have w944681 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [w304552]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [w944681, w171211]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, w721472]; ring
  have hD : ∀ α, w286504 (r α) ((w785716 α).n) (F α) (w785716 α).w024352 m c M j₀ vr a (vr * j₀) := fun α =>
    { w067287 := (w700477 α).1
      r_le := (w700477 α).2.1
      w251324 := fun μ h => (w172889 α μ h).1
      w146300 := fun μ h => (w172889 α μ h).2.trans (min_le_left _ _)
      w994545 := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (w172889 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      w897022 := hFa α
      w749041 := fun μ hμ μ' hμ' h => w908669 α μ μ' hμ h
      w414582 := w115941 α
      w026244 := w596009 _
      w500977 := fun μ => (w136199 _ μ).1
      w318159 := fun μ => (w136199 _ μ).2
      w489440 := fun μ h => w535309 _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left w757985 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [w095346]; ring
        linarith only [e1, e2, h])
      w138912 := fun μ h => w261015 α μ h.1 h.2
      w792478 := by positivity
      w120203 := by
        have e1 := mul_le_mul_of_nonneg_right (w700477 α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, w685229]
      w449399 := by linarith only [w978798]
      top_le := le_rfl }
  have w404670 : 100 ≤ T := P.sc.w487912
  have w081952 : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [w978798, w304552]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.w319990
  have w332728 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have w287615 : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, w039754⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (w785716 α).w024352 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (w785716 α).w024352 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have w578199 : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (w785716 α).w024352 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (w785716 α).w024352 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    w686001 (hD α) (div_pos (mul_pos (by linarith [(w700477 α).1]) ha0) (w332728 Q))
  have w056012 : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [w039754]; split_ifs with h
    · exact Or.inr ⟨h, ((w578199 α Q).2.trans (min_le_right _ _)).trans w056012⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [w039754]; split_ifs
    exacts [(w578199 α Q).1, le_rfl]
  have w630804 : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [w039754]; split_ifs
    · have h := (w578199 α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (w700477 α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (w332728 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (w332728 Q).le
  have w881253 : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg w094685
  have hlg : ∀ α, Real.log (↑(w430843 (w785716 α).n) + 1) =
      (((w785716 α).n + P.w375572 + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, w939040]
  have w846827 : ∀ α, Real.log (↑(w430843 (w785716 α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ w881253
    exact_mod_cast (by have := (w700477 α).2.2.1; have := P.w354613; omega)
  have w337848 : ∀ α, 0 ≤ Real.log (↑(w430843 (w785716 α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have w959942 : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le) (w846827 α) (w337848 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w941003 : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.w425495
  have w122429 : 0 < ℓ := by linarith [P.w698387]
  have w646646 : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have w555566 : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle w555566
    linarith only [e1, e2, w959942, w941003, hX1]
  have w634891 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have w694113 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, w694113, w941003]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.w920849 P.q₀ P.w993878 (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.w127995) P.L w785716 iA w563421 P.w755441 P.w614845
    (fun α => (w700477 α).2.2.2) h1 h0 (fun α => (w700477 α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (w785716 α).n + P.w375572) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (w700477 α).2.2.1; have := P.w354613; omega) P.w233750
    (fun α => P.w796229.trans (w273856 _ _ (Nat.le_add_left _ _))) le_rfl P.w987983
    (fun α => w430843 (w785716 α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.w085183)
    w412579 JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ w239323 w982678 (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.w475851) hDA w634891 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [w304552])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (w287615 Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 w630804
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (w332728 Q).le)
  have w336326 : 0 ≤ w568087 := le_trans (by positivity) w199864
  have w020744 : w568087 * j₀ / wd ≤ 1 := by
    rw [div_le_one w807260, w721472]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [w304552]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have w694113 := mul_le_mul_of_nonneg_right (w953022.trans e1) e2.le
    linarith only [w694113]
  have hS := w965697 w785716 iA w563421 P.w755441 (fun α => (w700477 α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (w568087 := w568087) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl w627908 w807260 hm0 rfl w336326 w020744 (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have w481416 := (w287615 Q hQ).1
      have w672386 : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le; linarith only [e1]) (by positivity) w481416
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (w050955 α).1)
    (div_nonneg hβ.le (by linarith only [w404670])) s
    (fun α Q _ => by
      rw [w039754]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have w716757 : ∀ α, r α * a = P.g.β * Real.exp ((w563421 α : ℝ) * P.g.η) := w627908
  simp only [← w716757] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [w978798, w304552]
  have w334929 : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, w304552]
  have w459353 : (m : ℝ) ≤ T := hvm.trans (w334929.trans hZT)
  have w707900 : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [w978798]) (by nlinarith only [w304552])
    linarith only [this, w334929, hZT]
  have w154330 : Real.log T ≤ ℓ := P.w394508
  have w218792 : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) w707900).trans w154330
  have w985095 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans w154330
  obtain ⟨hS0, hS1⟩ := w124278 ⌈8 * (c : ℝ) * m⌉₊ w081952
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.w767006
  have w049081 : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w304552
  have hDA := w780370 (r := r) (nn := fun α => ((w785716 α).n : ℝ)) (a := a) (w568087 := w568087) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (w670658 := P.L * P.g.η) (m := m) (nb := ((P.w375572 + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(w700477 α).1], (w700477 α).2.1⟩) P.w698387 w881253 hlq
    (by linarith only [hlq, w218792, w049081, P.w698387]) P.w899194 hn w336326
  have w840625 : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * w568087 * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have w523214 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.w118387 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have w491383 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.w755441
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, w218792]
  have w220255 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [w978798])
      nlinarith only [this, w304552]
    have := (Real.log_le_log (by positivity) h).trans w985095
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [w220255, P.w698387]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have w670198 : β ≤ j₀ := by rw [w095346]; nlinarith only [w978798, hβ]
  exact w573690 hc w532320 P.w698387 P.w740741 w199864 ha0 hβ (by linarith only [w670198, w685229, hβ]) w459353
    (fun α => ⟨(w700477 α).1, (w700477 α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (w700477 α).2.2.1⟩)
    (fun α => ⟨by positivity, ((w050955 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, w630804 α Q⟩) hη.le w523214 (by positivity) w491383 P.w388802
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [w985095])) w840625
    (le_of_eq (by rw [← hmM]; ring)) key
    (w234436 (by positivity) (by linarith only [w304552]) (by positivity)) hY

end w883580
