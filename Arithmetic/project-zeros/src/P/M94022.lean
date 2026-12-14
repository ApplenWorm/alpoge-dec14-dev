module

public import P.M25214
public import P.M32236
public import P.M52545
public import P.M47793
public import P.M32419

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w830125 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) :
    E.v163401 r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [w541013.v163401, w883580.Field.w909024, v690086.w178017.w623945]
  rw [v690086.w178017.w432699 E.w]

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

theorem w555027 (E : w541013 L) {m r q : ℕ} (hq : E.w450967 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem w737329 (E : w541013 L) {m r q : ℕ} (w223311 : w668408 E.w E.sc m q) (hq : E.w450967 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast w555027 E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans w223311.2

theorem w571668 (E : w541013 L) {m r q j : ℕ} (hj : j < r) (w223311 : w668408 E.w E.sc m q)
    (hq : E.w450967 m (2 * r) q) : Real.log (Fintype.card (w778835 E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [w883580.Field.w778835, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (w737329 E w223311 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem w266981 (k : ℕ) (E : w541013 L) (hE : E.v364617 (4 * k + 20)) {m r q : ℕ} (hq : E.w450967 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hW := E.w654594.1.2
  have w813904 : E.sc.T ^ E.w229224 ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := hW.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) w813904
  have w352372 : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.w229224 := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have w206306 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ w857782) w352372
  have w053036 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simp only [w541013.Υ]
    push_cast
    nlinarith
  have w650637 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have w895930 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have w747623 : (1 : ℝ) ≤ E.Υ := w206306.trans w053036
  have w392077 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (w352372.trans w053036).trans (le_self_pow₀ w747623 (by norm_num))
  have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ w190203]
  have w337249 : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ w337249]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have w216720 : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ w857782 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans w650637
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left w216720 (mul_pos w895930 w337249).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem w785592 (k : ℕ) (E : w541013 L) (hE : E.v364617 (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (w522544 : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.w487912]
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w650637 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) E.w654594.1.2.2.2.1
  have w190548 : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w671926 : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right w857782 (sq_nonneg (E.A : ℝ))]
    · positivity
  have w903400 : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have w057948 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg w671926 w522544
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have w630199 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have w806963 : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [w190548]
  have w284046 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) w650637 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ w806963]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have w694113 : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [w284046, mul_le_mul_of_nonneg_left w284046 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem w046100 (E : w541013 L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (w223311 : w668408 E.w E.sc m q) (hq : E.w450967 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have w314915 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ w314915 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := w737329 E w223311 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem w163983 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → w668408 E.w E.sc m q → E.w450967 m (2 * r) q →
      w369767 X →
      w225675 (E.v911147 σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 w223311 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have w815779 : w369767 fun o (_ : Unit) => X o :=
    w368836.w879404 hX (Equiv.funUnique Unit (w778835 E.w.D q)).symm.bijective
  obtain ⟨Ê, w943045, hpr⟩ := w111521.w095266 (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) w815779
  set V := Ê () with w885043
  have hV : w369767 V := ((w834876 (E := Ê)).1 w943045).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with w357142
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with w119154
  have w551961 : 0 ≤ τ := by positivity
  have w632879 : τ ≤ τ' := w266981 k E hE hq
  have w198814 : v780494 (fun o => E.v163401 r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [w830125 E r X, ne_comm, w885043]
  have w571026 : τ' ≤ 1 / 4 := by
    rw [w119154]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * w176568 (τ + τ') E.sc.T with w930953
  have w596599 := w371216.w918485 (c₁ := k + 3) w879478 w551961 w632879 w119154
  have w522544 : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [w930953]; linarith
  have hdist : ∀ j < r, dist (w851296 E.w.W (E.v163401 (j + 1) X)) (w851296 E.w.W (w493776 E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := w326286 E (Nat.succ_le_of_lt hj) X
    have w035535 : Loc (E.v163401 (j + 1) X) := by
      have e' : E.v163401 (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => w830125 E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have w532732 : Loc (w493776 E (j + 1) V) := Loc.comp hV.1 (fun v c => v040221 E.P (j + 1) (v c))
    have w997945 : v780494 (fun o => E.v163401 (j + 1) X o ≠ w493776 E (j + 1) V o) ≤ τ + τ' := by
      refine (w068157 fun o ho h => ho ?_).trans (w198814.trans (by linarith))
      rw [e]
      unfold w493776
      rw [h]
    exact w545772 E.w.W w035535 w532732 w997945 (by linarith) (w571668 E hj w223311 hq)
  have w137697 := w440029 E σ X V hσ h0 hA hV w522544 hdist
  refine w137697.trans ((add_le_add_iff_left _).2 ?_)
  exact w785592 k E hE (by positivity) (w046100 E σ hσ hA h0 w223311 hq) w522544 hδ

end w920300.w541013.w777362

end
