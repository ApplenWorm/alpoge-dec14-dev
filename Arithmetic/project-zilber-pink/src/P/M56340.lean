module
public import P.M77734
public import P.M14558
public import P.M24888
public import P.M08527
public import P.M19006
public import P.M74274
public import P.M17167

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w883580.Field w883580.w074066 w883580.Field.v690086.w028429

set_option maxHeartbeats 800000 in
theorem w621260 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L)
    (w144644 : w796216 L) (hC : w354439 L) (hR : w327258 L) (w307653 : w782170 L) :
    ∃ c c' w879939 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : w178017 L) (m : ℕ) (q₀ : Nat.Primes)
      (P : w022612 w c c' w879939 cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, w761053 L σ p * Real.log p *
          (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            w873176 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, w005232⟩ := w144644
  obtain ⟨w879939, hineq⟩ := w564037 L hH hC hR w307653
  obtain ⟨cH, w365556⟩ := w334618 L hH
  refine ⟨c, c', w879939, cH, hc, 10 ^ 7 * ((c : ℝ) + w879939 + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, w785716, iA, w563421, F, w568087, w532320, hkle, w199864, w953022, w700477, w627908, h1, h0, w050955, w115941, w172889, hFa, w908669,
    w261015, hsum, hn, w844735⟩ := w005232 w m P.ℓ P.sc P.sc₁ P.g P.Lp P.w507635 P.w698387 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.w272391 P.w038052 P.w490487 P.w003863 P.w740741 P.w358998 P.w551512 P.w449399 P.w562556
    P.w127995
  clear w005232
  have w304552 : (2 : ℝ) ≤ m := P.w698387.trans P.w740741
  have hm0 : (0 : ℝ) < m := by linarith only [w304552]
  have hβ := P.g.w751549
  have hη := P.g.w890138
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w171211 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have w094685 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have w372449 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w372449
  obtain ⟨w081952, w377028, hZT, w985095, w774880, -, -, w757985, w040200, -, w459353, w401894, w961026, w117756, w231105, -, w160814, w523214,
    w491383, w172296, hlq, w628739, hY⟩ := w510302 P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with w499597
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with w012822
  have w978798 : 2 ≤ vr := P.w406701
  set j₀ := β * vr with w095346
  set wd := j₀ * (m : ℝ) ^ c with w721472
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with w512847
  have w807260 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have w404670 : 100 ≤ T := P.sc.w487912
  have w233427 : (4 * Z) ^ Fintype.card w.D ≤ T := P.w106949
  have w533416 : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.w562556
  have w733197 : 32 * (c : ℝ) * m ≤ Z := P.w081707
  have : NeZero P.w875734 := ⟨by omega⟩
  have w680533 : 0 ≤ Real.log (P.w875734 : ℝ) := Real.log_nonneg (by exact_mod_cast w961026)
  obtain ⟨w430843, hgq⟩ : ∃ w430843 : ℕ → ℕ, ∀ n, w430843 n + 1 = P.w255117 n :=
    ⟨fun n => P.w255117 n - 1, fun n => Nat.sub_add_cancel (P.w390469 n)⟩
  have w939040 : ∀ n, (↑(w430843 n) + 1 : ℝ) = (P.w255117 n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨w536415, w970366, w916902⟩ := w479966 P hc
  have w826553 : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((w430843 n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) w117756
    rw [hgq]; exact_mod_cast w401894 n hn
  have w430232 : w.w819806 cH P.sc₁ P.g P.T' := by
    have h := P.w795916; unfold w178017.w819806 w386538 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have w817069 : ∀ α, Nonempty (w.w514595 P.sc₁ 1 (w430843 (w785716 α).n + 1) (P.g.w771401 (iA α) (w563421 α))) := by
    intro α
    have hb := w700477 α
    rw [← P.g.w858808 hb.2.2.2.2.2]
    refine w365556 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.w146888) (by rw [P.e₁]; exact P.w813536) w430232
      (by rw [P.G₁]; exact P.w668008) (by rw [P.τ₁]; exact P.w129711) (by rw [P.τ₁]; exact P.w350539) _ _
      (v088177.w984150 _ (fun i => ?_)) (v088177.w744601 _) (v088177.w269961 _) ?_ ?_
    · rw [P.n₁]; unfold w566519.w368565; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.w347380 _ hb.2.2.1
    · rw [P.T₁]; exact w826553 _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.w514595 P.sc σ P.w875734 ((w785716 α).w114037 (iA α))) := by
    intro α
    have hb := w700477 α
    rw [← (w785716 α).w469412 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine w365556 w σ P.sc P.g P.T' P.w146888 P.w813536 P.w795916 P.w668008 P.w129711 P.w350539 _ _
      (v088177.w984150 _ (fun i => ?_)) (v088177.w744601 _) (v088177.w269961 _) ?_ w117756
    · rw [P.n_eq]; unfold v298554.w924992 v298554.w721853; dsimp only
      have := (w785716 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold v298554.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.w455031
  have w412579 := fun α => (w817069 α).some
  have JB := fun α => (hJB α).some
  obtain ⟨w239323, w982678⟩ := w844735 1 σ P.w875734 w430843 P.w248289 P.w388802
    (fun α => by
      have hb := w700477 α
      obtain ⟨hA1, hA2⟩ := P.w467997 (w785716 α).n hb.2.2.1
      refine ⟨by rw [w939040]; exact hA1, ?_, by rw [w939040]; exact hA2⟩
      rw [hgq]; exact w401894 _ hb.2.2.1) w412579 JB
  have htA : ∀ α, w563421 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (w563421 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := w627908 α
    linarith only [h2, h3, h4, w533416, ha0]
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
  have w332728 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have w609939 : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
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
  have w619423 : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (w563421 α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    w544047 hc1 hm0 hmM ha0 (w700477 α).2.1 (w050955 α).1 (w627908 α) hQ
  obtain ⟨p₀, hp₀⟩ := w772486 (L := L) P.w116731
  have hQs : ∀ Q ∈ P.Qs, w767388 L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (w563421 α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.w109294 Q hQ
    refine ⟨P.w304831 Q hQ, fun h => ?_, by linarith only [hhi, w377028], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, w774880]
    · have w306891 := w619423 _ (w733197.trans hlo.le) α
      have : 0 ≤ β * Real.exp (w563421 α * P.g.η) := by positivity
      linarith only [w306891, this]
  have hPs : ∀ p ∈ w899822 σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.w809109 < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (w563421 α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (w463148 σ S p).1 hp
    obtain ⟨h32, w903077⟩ := w609939 _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [w903077, w081952]) _).trans w233427,
      w619423 _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.w809109 ≤ ℓ := P.w490487
      have w694113 : ℓ ≤ m := P.w740741
      linarith only [e2, w694113, e1, h32]
    · have := (P.w109294 _ hmem).1; linarith only [this, w903077]
  have w916828 : ∀ α, w430843 (w785716 α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (w785716 α).n * P.v₁ :=
    fun α => by rw [hgq, P.w387922, P.w026254]
  have w144866 : ∀ α, P.w875734 = (w430843 (w785716 α).n + 1) * 2 ^ (P.e (2 * m) - P.e (w785716 α).n) := fun α => by
    rw [hgq]; exact w536415 _ (w700477 α).2.2.1
  have hu : ∀ α, T ^ w879939 * ((q₀ : ℕ) : ℝ) ^ ((((w785716 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (w785716 α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.w990192 _ (w700477 α).2.2.1
  have hv₁ : T ^ w879939 ≤ (P.v₁ : ℝ) := by rw [P.w037168]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (w879939 * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.w026254]; exact P.w890196
  have w922698 : (Fintype.card w.D : ℝ) * Real.log (P.w875734 : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.w388802 (by positivity)
  have w797648 : ((m : ℝ) ^ c') ^ w879939 ≤ β := by rw [← pow_mul]; exact P.w475851
  have w941003 : 2 * (m : ℝ) ^ c' * a * Real.log (P.w875734 : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.w425495
  have w439466 : ∀ α, Real.log (↑(w430843 (w785716 α).n) + 1) ≤ Real.log (P.w875734 : ℝ) := fun α => by
    rw [w939040]; exact (w916902 _ (w700477 α).2.2.1).2
  have w706858 : ∀ α, 0 ≤ Real.log (↑(w430843 (w785716 α).n) + 1 : ℝ) := fun α => by
    rw [w939040]; exact (w916902 _ (w700477 α).2.2.1).1
  have w122429 : (0 : ℝ) ≤ ℓ := by linarith [P.w698387]
  have w033673 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg w122429 c
  have hX2 : 0 ≤ 2 * a * Real.log (P.w875734 : ℝ) := mul_nonneg (by positivity) w680533
  have w959942 : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) ≤ k * (2 * a * Real.log (P.w875734 : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.w875734 : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le) (w439466 α) (w706858 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le w033673 : (0 : ℝ) ≤ a * ℓ ^ c)
    have w694113 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) w033673
    linarith only [e1, e2, w694113, w959942, w941003]
  have w634891 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) w033673 : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.w875734 : ℝ) := mul_nonneg (by positivity) w680533
    have w694113 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) w033673
    linarith only [e1, e2, w694113, w941003]
  have w670198 : β ≤ j₀ := by rw [w095346]; nlinarith only [w978798, hβ]
  have w524668 : β ≤ a := by linarith only [w670198, w685229, hβ]
  have w248188 : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [w404670])
    linarith only [this, w524668, ha0]
  have w912068 : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left w040200 hβ.le
    linarith only [this, w533416, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.w920849 P.w835297 σ q₀ p₀ hp₀
    P.w116731 P.w993878 (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.w127995) P.Lp w785716 iA w563421
    P.w755441 P.w614845 (fun α => (w700477 α).2.2.2) h1 h0 (fun α => (w700477 α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (w785716 α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (w785716 α).n)) P.v₁ (fun α => w430843 (w785716 α).n + 1)
    P.w875734 ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) w916828 w144866 hu hv₁ hN₀ w922698 P.w048968 w412579 JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ w239323 w982678 (one_le_pow₀ (by linarith)) w797648 hDA w634891 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [w304552]))) (w899822 σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => w630804 α p.1.P) (fun p => div_nonneg (by positivity) (w332728 _).le) (2 * a) w248188 w912068
    (fun α => le_of_eq_of_le (w627908 α).symm (mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le))
  have w716757 : ∀ α, r α * a = P.g.β * Real.exp ((w563421 α : ℝ) * P.g.η) := w627908
  simp only [← w716757, Fintype.card_fin] at hI
  let w354531 : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.w368565 (iA α) (w563421 α)).w464261 (r α * a) (s α Q) (Q : ℕ) +
    ((w785716 α).w924992 (iA α)).w464261 (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.w809109 ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    w879939 * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * w354531 Q ≤
      (∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.w809109 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := w144266 w σ S w354531
    have e2 := w144266 w σ S HH
    calc _ = ∑ p ∈ w899822 σ S, w.w866283 p * w354531 p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ w899822 σ S, w.w866283 p * HH p.1.P +
          k * (10 ^ 4 * w.w809109 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.w026254] at hI'
  let w413455 : Nat.Primes → ℝ := fun Q => w873176 ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    w873176 (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let w570507 : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((w785716 α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have w336326 : 0 ≤ w568087 := le_trans (div_nonneg hm0.le w033673) w199864
  have w020744 : w568087 * j₀ / wd ≤ 1 := w361865 hc w304552 (by positivity) w953022
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * w568087 * a * (Real.log (Q : ℕ) * w413455 Q) - Real.log (Q : ℕ) * w570507 Q ≤
      Real.log (Q : ℕ) * w354531 Q := by
    intro Q hQ
    have w481416 : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (w609939 Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := w965697 w785716 iA w563421 P.w755441 (fun α => (w700477 α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (w568087 := w568087)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl w627908 w807260 hm0 rfl w336326 w020744 w033673
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (w700477 α).2.1 ha0.le; linarith only [e1])
                (by positivity) w481416
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (w050955 α).1)
      (div_nonneg hβ.le (by linarith only [w404670])) s
      (fun α Q' _ => by
        rw [w039754]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have w800729 : ∀ Q : Nat.Primes, 0 ≤ w761053 L σ (Q : ℕ) ∧ w761053 L σ (Q : ℕ) ≤ 1 :=
    fun Q => w002620 σ _
  have w429428 : (∑ α, r α) * w568087 * a * ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * w413455 Q -
      ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * w570507 Q ≤
      ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * w354531 Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (w800729 Q).1
    calc _ = w761053 L σ (Q : ℕ) * ((∑ α, r α) * w568087 * a * (Real.log (Q : ℕ) * w413455 Q) -
          Real.log (Q : ℕ) * w570507 Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have w596486 : ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.w809109 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        w879939 * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (w800729 Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.w373402
    gcongr
  have hX := w374405 (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := w761053 L σ) (by positivity) (by linarith only [w304552]) (by positivity) (fun p => w002620 σ p)
  obtain ⟨w334506, w430054⟩ := w124278 ⌈8 * (4 * (c : ℝ)) * m⌉₊ w081952
  have hS0 : ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (w800729 Q).2) ?_
    linarith only [w334506, hZT]
  have hS1 : ∑ Q ∈ S, w761053 L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (w800729 Q).2) (w332728 Q).le) ?_
    linarith only [w430054, w985095]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast w231105
  have w048902 : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have w132730 : ∑ α, r α * a * Real.log (↑(w430843 (w785716 α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((w785716 α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (w879939 : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(w700477 α).1]) ha0.le)) le_rfl
    rw [w939040]; exact w970366 _ (w700477 α).2.2.1
  have w881253 : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg w094685
  refine (w053514.w276996 (Ps := S) (sh := fun Q => w761053 L σ (Q : ℕ)) (r := r)
    (n := fun α => ((w785716 α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := w413455) (w568087 := w568087) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := w879939) (w809109 := w.w809109)
    (w900349 := Real.log (P.N₀ : ℝ)) hc w532320 P.w698387 P.w740741 w199864 ha0 hβ w524668 w459353
    (fun α => ⟨(w700477 α).1, (w700477 α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (w700477 α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((w050955 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((w050955 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, w630804 α Q⟩) w800729 hη.le w523214 (by positivity) w491383 (by positivity) w172296 w110546 w881253 hlq
    (by positivity) w628739 P.w490487 w048902 w160814 hS0 hS1 w132730 (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact w429428.trans (hI'.trans (add_le_add (add_le_add le_rfl w596486) le_rfl))

end w883580.Field.v690086
