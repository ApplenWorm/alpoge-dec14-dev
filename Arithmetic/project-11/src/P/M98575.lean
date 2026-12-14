import P.M74046
import P.M40161
import P.M82282

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

private theorem w958654 {L : Type*} [w694147 L] (c : ℝ≥0) (x : w560912 L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [w903466.v720974, w560912.w767154]
  · rwa [w560912.w927538 hc, zero_div]

private theorem w254495 {L : Type*} [w694147 L] (x y : w560912 L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (w560912.w486757 x y 0 0)

private theorem w549215 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type}

private theorem w863740 [DecidableEq ι] {dep : ι → ℕ} (r : w036615 dep → ℝ≥0) (c : w036615 dep)
    (s : Finset (w036615 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, w517334⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem w457647 [DecidableEq ι] {K : w444176 d n}
    {dep : ι → ℕ} [Fintype (w036615 dep)] (h : K.w919035) (Z : w536022 dep → w226370) (x : w036615 dep →
        A.M.F)
    (r : w036615 dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.w876224 Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (w036615 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.w876224 Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [w560912.w767154]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using w444176.w009787 h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.w876224 Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).v246168 h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [w863740 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.w502595 h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact w254495 _ _ (w958654 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem w838534 {dep : ι → ℕ} (N : ℕ) (t : w036615 dep → ℝ≥0)
    (α : w536022 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (w549215 n (G.w036615.v879376 α.1))
  obtain ⟨β, w517334⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace v235887.v295377
variable [Fintype ι] [DecidableEq ι] {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : v235887 K dep τ} (V : a.v295377)

theorem w351147 (h : K.w919035) (hs : w554842 K dep τ) (t : w036615 dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.w717789 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.w130487 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.w118401
  have w194011 : Fintype.card (w536022 dep) ≤ K.Q ^ 15 := (w525460 h hs).2.2
  have w149162 : Fintype.card (w036615 dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at w194011
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.w037240 20
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (w036615 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have w306891 := h.w811410 (i := 15) (j := 16) (by norm_num)
    have h21 := h.w811410 (i := 20) (j := 21) (by norm_num)
    have w147580 := h.w037240 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w755268 : (Finset.univ : Finset (w036615 dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : w036615 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right w128625.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.w876224 a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.w717789 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, w424931⟩ := w457647 h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.w978070 60).le hx hr Finset.univ w755268
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => w958654 _ _ (w424931 S fun b _ => ?_)⟩
  ·
    have w374197 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.v246168 h N
    have w002935 :=
      (w444176.w977628 (Z' := a.frame) h 1 a.w024166 (fun α => (a.size α).2) w194011).2.1
    have hd := (abs_sub_le_iff.1 (w374197.w890664 h w002935 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.w717789 10
    have w605702 : K.w014017 = (K.Q : ℝ) ^ 10 * u := by
      rw [h.w257874 (a := 10) (i := 0) rfl, w444176.w346492]
    have hsum : ∑ α : w536022 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (w838534 N t α)).trans ?_
      simpa using (show (Fintype.card (w536022 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast w194011)
    have hgd : w982958.w530450 K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((w982958.w485728.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.w108856 18) (h.w978070 10)).le).2
      refine (mul_le_mul h.w273181 hsum (by positivity) (by positivity)).trans ?_
      rw [w605702]
      nlinarith [h.w108856 36, sq_nonneg u]
    have w560937 : (N : ℝ) * K.w717789 60 = K.w717789 40 := by
      rw [hN, Nat.cast_pow]
      exact h.w257874 rfl
    have w429335 : (K.Q : ℝ) ^ 15 * K.w717789 40 = K.w717789 25 := h.w257874 rfl
    have hcard : (Fintype.card (w036615 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast w149162
    have w558590 : K.w717789 40 ≤ u := h.w216088 (by norm_num)
    have w239270 : K.w717789 25 ≤ u := h.w216088 (by norm_num)
    have hu1 : 1 ≤ u := h.w823120 (by norm_num)
    have w643135 := mul_le_mul_of_nonneg_right
      (h.w473987 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have w147580 := mul_le_mul_of_nonneg_right
      (h.w473987 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have w075174 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.w108856 15).le hu1
    have w806489 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.w429866 15)
    have w439582 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.w978070 40] : (0 : ℝ) ≤ K.w717789 40 + 1)
    have w068227 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [w560937] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ w128625, w068227]
    exact hdist
  ·
    have w107972 : V.w130487 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.w903153]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.w281947 0 (Pi.single b 1) 0).1
    exact (w107972 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end v235887.v295377

end w403962.w816080
