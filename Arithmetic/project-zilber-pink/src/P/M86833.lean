import P.M98841
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

section
variable {X Y : Type} {r : X → X → Prop} {k m : ℕ} {a b c : X}
theorem w575020 : w175802 r 0 a b ↔ a = b :=
  ⟨fun ⟨_, h0, h1, _⟩ => h0.symm.trans h1, fun h => ⟨fun _ => a, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
theorem w879376 : w175802 r (k + 1) a c ↔ ∃ b, w175802 r k a b ∧ r b c := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    exact ⟨x k, ⟨x, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 k (by omega)⟩
  · rintro ⟨b, ⟨x, h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if i ≤ k then x i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases h : i < k
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · obtain rfl : i = k := by omega
      simpa [h1] using h3
theorem w225690 : w175802 r 1 a b ↔ r a b := by simp [w879376, w575020]
theorem w175802.v758983 (w815056 : k ≤ m) (hb : r b b) (h : w175802 r k a b) : w175802 r m a b := by
  induction m, w815056 using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact w879376.2 ⟨b, ih, hb⟩
theorem w175802.trans (h : w175802 r k a b) (h' : w175802 r m b c) : w175802 r (k + m) a c := by
  induction m generalizing c with
  | zero => exact w575020.1 h' ▸ h
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := w879376.1 h'
    exact w879376.2 ⟨y, ih h1, h2⟩
theorem w175802.symm (hs : ∀ x y, r x y → r y x) (h : w175802 r k a b) : w175802 r k b a := by
  induction k generalizing b with
  | zero => exact w575020.2 (w575020.1 h).symm
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := w879376.1 h
    rw [add_comm]
    exact (w225690.2 (hs _ _ h2)).trans (ih h1)
theorem w175802.map {r' : Y → Y → Prop} (f : X → Y) (hf : ∀ x y, r x y → r' (f x) (f y)) (h : w175802 r k a b) :
    w175802 r' k (f a) (f b) := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨fun i => f (x i), congrArg f h0, congrArg f h1, fun i hi => hf _ _ (h2 i hi)⟩
theorem w175802.flat (h : w175802 (w175802 r k) m a b) : w175802 r (m * k) a b := by
  induction m generalizing b with
  | zero => rw [zero_mul]; exact w575020.2 (w575020.1 h)
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := w879376.1 h
    rw [Nat.succ_mul]
    exact (ih h1).trans h2
theorem w166409 (hb : r b b) : w175802 r k b b := (w575020.2 rfl).v758983 (Nat.zero_le _) hb
end

theorem w832387 : w883580 := fun _ _ _ _ _ _ _ _ _ =>
  ⟨w175802.v758983, w175802.trans, w175802.symm, w225690.symm, w175802.map, w175802.flat⟩

theorem w905717 : w582107 := by
  classical
  intro _ G X _ _ r F w385834 T k f₀ hr hs hi hF w112154 hj hT h0
  set A := w175802 r (2 * k + 1) with hA
  have w574571 : ∀ x, A x x := fun x => w166409 (hr x)
  have As : ∀ x y, A x y → A y x := fun x y h => h.symm hs
  have w849500 : ∀ (γ : G) x y, A x y → A (γ • x) (γ • y) := fun γ x y h => h.map _ (hi γ)
  have ind : ∀ Q : X → Prop, Q f₀ → (∀ f ∈ F, ∀ f' ∈ F, Q f → A f f' → Q f') → ∀ f ∈ F, Q f := by
    intro Q q0 qs f hf
    have : ∀ x, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w385834 ∧ y ∈ w385834) f₀ x →
        ∀ f ∈ F, w175802 r k x f → Q f := by
      intro x hx
      induction hx with
      | refl => exact fun f hf h => qs _ h0 _ hf q0 (h.v758983 (by omega) (hr _))
      | tail _ h2 ih =>
        intro f hf h
        obtain ⟨f1, hf1, h1⟩ := w112154 _ h2.2.1
        refine qs _ hf1 _ hf (ih _ hf1 h1) ?_
        have := ((h1.symm hs).trans (w225690.2 h2.1)).trans h
        rwa [show k + 1 + k = 2 * k + 1 by ring] at this
    exact this f (hj _ h0 _ hf) f hf (w166409 (hr _))
  let B : ℕ → X → Prop := fun j f => ∃ γ : G, w175802 A j f₀ (γ • f)
  have w139207 : ∀ j f, B j f → B (j + 1) f := fun j f ⟨γ, h⟩ => ⟨γ, h.v758983 (by omega) (w574571 _)⟩
  have w962288 : ∀ j (γ : G) f, B j (γ • f) ↔ B j f := fun j γ f =>
    ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have w858269 : ∀ j, B j f₀ := fun j => ⟨1, by rw [one_smul]; exact w166409 (w574571 _)⟩
  have w609506 : ∀ j, (∀ f ∈ F, B j f) ∨ j + 1 ≤ (T.filter (B j)).card := by
    intro j
    induction j with
    | zero =>
      obtain ⟨γ, hγ⟩ := hT _ h0
      exact Or.inr (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hγ, (w962288 _ _ _).2 (w858269 _)⟩⟩)
    | succ j ih =>
      rcases ih with ih | ih
      · exact Or.inl fun f hf => w139207 _ _ (ih f hf)
      by_cases hc : ∀ f ∈ F, B (j + 1) f → B j f
      · refine Or.inl fun f hf => w139207 _ _ (ind (B j) (w858269 _) ?_ f hf)
        rintro f _ f' hf' ⟨γ, h⟩ ha
        exact hc _ hf' ⟨γ, w879376.2 ⟨_, h, w849500 γ _ _ ha⟩⟩
      · push Not at hc
        obtain ⟨f, hf, h1, h2⟩ := hc
        obtain ⟨γ, hγ⟩ := hT _ hf
        refine Or.inr (lt_of_le_of_lt ih (Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩))
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, w139207 _ _ (Finset.mem_filter.1 ht).2⟩
        · exact h2 ((w962288 _ _ _).1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hγ, (w962288 _ _ _).2 h1⟩))).2)
  have all : ∀ f ∈ F, B T.card f := (w609506 T.card).resolve_right fun h => by
    have := Finset.card_filter_le T (B T.card)
    omega
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eq_top_iff]
    intro γ _
    have := ind (fun y => ∀ γ' : G, w175802 A T.card f₀ (γ' • y) → γ'⁻¹ ∈ Submonoid.closure
      {γ : G | w175802 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)}) ?_ ?_ (γ • f₀) (hF _ _ h0) γ⁻¹
      (by rw [inv_smul_smul]; exact w166409 (w574571 _))
    · simpa using this
    · intro γ' h
      refine Submonoid.subset_closure (w175802.flat ?_)
      have := (h.map _ (w849500 γ'⁻¹)).symm As
      rw [inv_smul_smul] at this
      exact this.v758983 (by omega) (w574571 _)
    · intro f hf f' _ ih ha γ' h
      obtain ⟨γ₁, h1⟩ := all f hf
      rw [show γ'⁻¹ = γ₁⁻¹ * (γ₁ * γ'⁻¹) by group]
      refine mul_mem (ih _ h1) (Submonoid.subset_closure (w175802.flat ?_))
      have h2 := (h.map _ (w849500 (γ₁ * γ'⁻¹))).symm As
      rw [mul_smul γ₁ γ'⁻¹ (γ' • f'), inv_smul_smul] at h2
      have := (h1.trans (w225690.2 (w849500 γ₁ _ _ ha))).trans h2
      rwa [show T.card + 1 + T.card = 2 * T.card + 1 by ring] at this
  · obtain ⟨γ, h⟩ := all f hf
    exact ⟨γ, w175802.flat (h.v758983 (by omega) (w574571 _))⟩

def w812946 {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) h
theorem w771501 {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) (t : ℂ) :
    (w812946 h b o).eval t = eval (b + t • o) h := by
  unfold w812946
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i))) h = _
  congr 2
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl
theorem w569667 {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    w812946 h b o ≠ 0 := fun h0 => hb (by
  have := w771501 h b o 0
  rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm)
theorem w286367 {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    w095070 h b o = ((w812946 h b o).roots.toFinset : Set ℂ) := by
  ext t
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (w569667 hb o), Polynomial.IsRoot, w771501]
  rfl
theorem w832824 {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    (w095070 h b o).Finite := w286367 hb o ▸ Finset.finite_toSet _

theorem w104094 : w613543 := by
  intro d _ D b w r hD
  constructor
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hfin := w832824 hx.2 (y - x)
    let γ : ℝ → ℝ → d → ℂ := fun s t => x + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * I) • (y - x)
    have hγ : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by simp only [γ]; fun_prop
    have w000881 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ ball w r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have := (convex_ball w r).add_smul_sub_mem hx.1 hy.1 ht
      simpa [γ] using this
    obtain ⟨s, hs, hs'⟩ := ((infinite_of_mem_nhds (0 : ℝ) w000881).sdiff
      (hfin.image fun p => p.im / (p.re * (1 - p.re)))).nonempty
    refine ⟨γ s '' Set.Icc 0 1, ?_, ⟨0, by simp, by simp [γ]⟩, ⟨1, by simp, by simp [γ]⟩,
      isPreconnected_Icc.image _ (hγ.comp (Continuous.prodMk_right s)).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hs t ht, fun h0 => ?_⟩
    have t0 : t ≠ 0 := by rintro rfl; exact hx.2 (by simpa [γ] using h0)
    have t1 : 1 - t ≠ 0 := by
      intro h1
      obtain rfl : t = 1 := by linarith
      exact hy.2 (by simpa [γ] using h0)
    refine hs' ⟨(t : ℂ) + (s * (t * (1 - t)) : ℝ) * I, ?_, ?_⟩
    · show eval _ D = 0
      rw [← h0]; congr 2; simp only [γ]; abel
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, add_re, mul_re, mul_zero, mul_one, add_zero,
        zero_add, sub_zero]
      exact mul_div_cancel_right₀ _ (mul_ne_zero t0 t1)
  · obtain ⟨x0, hx0⟩ : ∃ x0, eval x0 D ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hD (MvPolynomial.funext fun x => by simpa using hc x)
    intro z
    have hd := (w832824 hx0 (z - b - x0)).countable.dense_compl ℝ 1
    have := map_mem_closure (f := fun t : ℂ => b + (x0 + t • (z - b - x0))) (t := {x | eval (x - b) D ≠ 0})
      (by fun_prop) hd (fun t ht => by simpa [w095070] using ht)
    simpa using this

theorem w773406 (w030712 : w468798.w710860) {g : ℕ} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : w467740 g)
    {σ : E → v996760 g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ w624951 g) :
    AnalyticAt ℂ (fun y => w468274 γ (σ y)) x :=
  ((((w030712 g).2.2 γ).1 _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem w498258 (w030712 : w468798.w710860) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} (hc : w925139 h S Γ) (hH : w539166 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → v996760 g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => w468274 γ (σ x), fun x hx => w773406 w030712 γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.w050415 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

end w810138.w527224
