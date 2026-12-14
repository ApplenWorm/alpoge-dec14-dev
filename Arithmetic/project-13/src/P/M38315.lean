import P.M89658
import P.M40766

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)

namespace w749415

theorem w552188 {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : v405171 top bot) (t : B → K) {v : σ → V}
    (w573381 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := w573381 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have w713276 : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', w713276] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem w411579 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : v405171 top bot) (c : B → R) (w : σ → 𝒜 → R) :
    w025540 top bot (-c) (w025540 top bot c w) = w := by
  funext α l
  have hb : ∀ β, w025540 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [w025540, hsep.2 _ β]
  simp only [w025540] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem w880839 {A : v166225} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.w682678)
    {top bot : B → σ} (hsep : v405171 top bot) (c : B → A.v129527) {w : σ → 𝒜 → A.v129527} (h : w999350 P w) :
    w999350 P (w025540 top bot c w) := by
  unfold w999350 w012146 at h ⊢
  convert w552188 hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, w025540, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem w951972 {A : v166225} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.w682678) {top bot : B → σ} (hsep : v405171 top bot) (c : B → A.v129527) (w : σ → 𝒜 → A.v129527) :
    w999350 P (w025540 top bot c w) ↔ w999350 P w := by
  refine ⟨fun h => ?_, w880839 P hsep c⟩
  simpa [w411579 hsep c w] using w880839 P hsep (-c) h

theorem w950355 {𝒜 : Type} {Z : 𝒜 → v936915} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : w354531} {π : ℝ}
    (hoff : w932892 (w060389 g Z) (v987712 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : w932892 (w060389 g⁻¹ Z) (v987712 ψ Z) π := by
  let e : w131897 ≃ᵐ w131897 :=
    { toEquiv := g.1, measurable_toFun := w194019 g, measurable_invFun := w194019 g⁻¹ }
  have hP : w682678.map e = w682678 := w376822 g
  unfold w932892 w080701.v780494 at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, w060389 g Z α ω ≠ v987712 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have w573381 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [w060389, v987712, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [w573381, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem w237746 {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.w682678} {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.w557519 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.w557519 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem w953202 {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.w682678} (hP : P ∈ S.W) (Z : 𝒜 → v936915) {w : σ → 𝒜 → A.v129527} (hw : w999350 P w)
    (p : ℝ) : S.w557519 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).w515110.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := v166225.w817772 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [w903466.zero_smul'] at hr hξ
  have w167635 : S.v749107 w 0 P E = 0 := hξ
  rw [hr, w167635, dist_self]

end w749415

open w749415 in
theorem w083213 : w643385 := by
  intro w072617 transfer point move w130928 w037948 A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := w037948 K hN
  have hM := w072617 K.S
  have hπ : 0 < K.π := hN.w987722.1
  have w275207 : K.S.w456622 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.w118401] : 1 ≤ K.Q))
    nlinarith [hN.w456622.1, hN.w456622.2.1]
  have hμ : 0 ≤ K.μ := hN.w456622.1.trans w275207
  have w592256 : K.S.v159054 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.w118401] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, w456294 := ?_, zero := ?_,
      w381272 := ?_, w130928 := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => w237746 K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff w275348 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff w275348
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ w275348 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (w950355 hoff hψ) w275348
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have w264636 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.w118401]) (by norm_num)
    have hlo : K.S.w135607 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans w264636))
    have w888618 : K.S.w135607 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans w264636))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo w888618).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact w237746 K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.w456294 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.w557519 P Z w 0 0 0 (i * K.π))
      fun P hP => w953202 K.S hP Z (hw P) _
    simpa [v501792.w710721] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : w999350 P w := (w951972 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).w381272 top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨w880839 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).w381272 top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (w130928 K.S Z).rep w a y e _ _ h.2

end w439130.w906888.w682013.v992012

end

end

noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w573220

private theorem w788815 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → v936915) (p : ℝ) :
    w932892 (w060389 1 (Z ∘ Prod.map f id)) (v987712 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, w060389 1 (Z ∘ Prod.map f id) x ω ≠ v987712 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [w060389, v987712, w080701.w361524.mpr (one_mem _)]
    rfl
  simp only [w932892, Nat.cast_zero, zero_mul]
  exact (w080701.w063112.w030168 h).le

end w573220

theorem w636221 : w151578 := by
  intro w411657 w656394 w806775 w889512 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c w512847 hf hint hab
    w579418 hrep
  have hrows := (w889512 K).1 σ
  have hsub : K.w765278 Z (K.w581994 σ ∘ f) b y e i c := by
    have h := (w806775 K hK (Z ∘ Prod.map f id) (K.w581994 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.w581994 σ ∘ f) 1 b y e i 0 c (fun _ => w512847 _) (w573220.w788815 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (w411657 K.S).mono hsub.2 le_rfl fun P hP w188411 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((w656394 K.S P (K.w581994 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab w579418).2]
  exact w188411.2 E hE

end w439130.w906888.w682013.v992012

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E.w816080 (v405171)
open w439130.G (w036615 w536022)

private theorem w364602 {ι : Type} {dep : ι → ℕ} :
    v405171 (fun β : w036615 dep => ((β, false) : w536022 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem w180352 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : w036615 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : w036615 dep) (hst : s β ≤ t β) (l : ℕ) :
    w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold w499190
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem w162663 : w039032 := by
  intro w467552 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : w346892 K dep z' = w025540 (fun β : w036615 dep => ((β, false) : w536022 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.w036615.v153197 β)) - K.val (z (G.w036615.v153197 β)))
      (w346892 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [w346892, G.v099498, w025540]
      simp
      ring
    · simp [w346892, G.v099498, w025540]
  rw [hfr]
  refine ((w467552 K hK F (w346892 K dep z)).w381272 (fun β : w036615 dep => ((β, false) : w536022 dep))
    (fun β => (β, true)) _ _ y e i m w364602 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (w180352 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)

namespace w346647

variable {A : v166225} {n : ℕ}

theorem w590140 {S : v501792 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → v936915}
    {p p' : ℝ} (h : S.w889322 Z p) (hp : p ≤ p') : S.w889322 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem w392628 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ v252340 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold v252340
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem w160768 {r : ℕ} (x : ℝ) : v252340 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [v252340]

theorem v540846 (K : v479324 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem w262372 {K : v479324 A n} (h : K.w306008) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.w794754 - K.w922789) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.w794754 - K.w922789)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.w189020 (i := 60) (j := 80) (by norm_num), h.w654653 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.w794754 - K.w922789) * 4 = 8 * c * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.w794754 - K.w922789) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ K.π := h.w987722.2

theorem w810261 {K : v479324 A n} (h : K.w306008) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.w922789) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.w794754 := mul_nonneg (Nat.cast_nonneg n) h.w846178.2.1
  have he : Real.exp (-K.w922789) ≤ Real.exp (n * K.S.w794754 - K.w922789) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.w922789)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.w189020 (i := 35) (j := 80) (by norm_num), h.w654653 35]
  rw [le_div_iff₀ (h.w654653 20)]
  calc 2 * c * Real.exp (-K.w922789) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.w794754 - K.w922789) * (K.Q : ℝ) ^ 20 := by
          have := h.w654653 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ K.π := h.w987722.2

theorem w029588 {K : v479324 A n} (h : K.w306008) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.w987722.1.le (by norm_num)
    (by linarith [h.w189020 (i := 0) (j := 20) (by norm_num)])

end w346647

open w346647 in
theorem w167491 : w146826 := by
  intro hB A n K hK
  have w887369 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → v936915) (z : 𝒜 → ℝ) (i : ℕ),
      w931289 Z z 0 → (∀ α, K.w922789 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.w889322 Z (i * K.π) ∧ K.S.w889322 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i w512847 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := w590140 ((hB Z z K.w922789 w512847).1 K.S hz) (w262372 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨w590140 h4 ?_, h4⟩
    nlinarith [hK.w987722.1]
  refine ⟨w887369, ?_⟩
  intro σ _ _ Z z w512847 hσ
  have hx := hK.w846178.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [v540846]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (w887369 Z (K.v687841 z) i w512847 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (w392628 hx l.2))
  · rw [v540846]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)))
  · intro α γ u hαγ hu
    have w578199 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have w579418 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have w700477 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.v687841 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.v687841 z l - K.w922789) := by
      intro v w573381 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := w573381 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.v687841 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.w922789) * Real.exp (v252340 K.x l.2 - K.w922789) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [v479324.v687841]; ring
          _ ≤ Real.exp (z α) * Real.exp (v252340 K.x l.2 - K.w922789) := by gcongr
          _ = Real.exp (K.v687841 z l - K.w922789) := by
              rw [← Real.exp_add]; congr 1; simp only [v479324.v687841, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.v687841 z) K.w922789 w512847).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) w578199 w579418 w700477
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        w038678 (w137006 α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [w038678, w137006]
      · simp [w038678, w137006, hl]
    rw [he] at hg
    exact hg.trans (w810261 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have w578199 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have w700477 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.v687841 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.v687841 z l - K.w922789) := by
      intro v w573381 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := w573381 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : v252340 K.x (∅ : K.C) ≤ 2 * K.x * K.r + v252340 K.x l.2 := by
          rw [w160768]; linarith [w392628 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.v687841 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.w922789 +
                (v252340 K.x l.2 - K.w922789)) := by
              gcongr; simp only [v479324.v687841]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.w922789) *
                Real.exp (v252340 K.x l.2 - K.w922789) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (v252340 K.x l.2 - K.w922789) := by gcongr
          _ = Real.exp (K.v687841 z l - K.w922789) := by
              rw [← Real.exp_add]; congr 1; simp only [v479324.v687841, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.v687841 z) K.w922789 w512847).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) w578199
      (fun v l hl => hnone v l hl) w700477
    exact ⟨g, hg.trans ((w810261 hK hcard).trans (w029588 hK))⟩

end w439130.w906888.w682013.v992012

end

end
