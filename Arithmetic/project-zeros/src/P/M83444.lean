module

public import P.M91130
public import P.M69944
public import P.M90802
public import P.M27736
public import P.M07945
public import P.M60266
public import P.M37519
public import P.M67120
public import P.M21759
public import P.M59365
public import P.M20950
public import P.M32095
public import P.M17259
public import P.M52030

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216 w920300.v599355

section Helpers

variable {w : w883580.w178017}

private theorem w919474 {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem w370131 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e) (he : e ≤ e') :
    w623087 y y' e' := fun X hX => (h X hX).trans he

private theorem w589528 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) : w623087 y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem w535929 {g : w566519} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') : i = i' := by
  unfold w566519.w158275 at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w860464, h2'⟩ := h'
  by_contra w713276
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.w751549.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.w890138.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne w713276 with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem w415791 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : v359527.w501028 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold v359527.w501028
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ w713276
      have hn : μ ∉ g.w158275 i := fun h => w713276 (w535929 h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold v359527.w501028
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem w512556 (g : w566519) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    w849085 n (v359527.w501028 g f) := by
  refine ⟨fun j => ?_, ⟨1, w415791 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v359527.w501028
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.w158275 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold v359527.w501028
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold v359527.w501028
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem w761709 {h : ℝ} (hh : 0 < h) : ((w964453 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold w964453
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem w582496 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (i₀ w202795 i : ℕ)
    (hi : i ∈ w766293 η i₀ w202795) :
    i < (w539914 h η hh hη w018422 i₀ w202795).K ∧
      (w539914 h η hh hη w018422 i₀ w202795).w158275 i ⊆ Set.Icc (3 * ((w964453 h : ℝ≥0) : ℝ)) (4 * ((w964453 h : ℝ≥0) : ℝ)) := by
  simp only [w766293, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold v599355.w864605 at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold w566519.w158275 at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp (i * (w539914 h η hh hη w018422 i₀ w202795).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp ((i + 1) * (w539914 h η hh hη w018422 i₀ w202795).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [w761709 hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have w079641 := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem w410462 (v : w920300.w047857.v617641) : v359527.w794213 0 v = 0 := by
  cases v <;> simp [v359527.w794213]

private theorem w879207 {sc : w816080} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.w514595 sc Q a) : ∃ J' : w.w514595 sc Q b, J'.tow223076.tow889322 = J.tow223076.tow889322 := by
  subst hab
  exact ⟨J, rfl⟩

private theorem w934827 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : v527728 f) (F : ∀ α, w889322 w (Γ α)) :
    w623087 (w145985 θ (v663963 f hf (w889322.v361912 F))) (v663963 f hf (w889322.v361912 fun α => w145985 θ (F α))) 0 := by
  intro X hX
  have hU := w723595 hf X hX
  have key := w438825 θ F (fun o => f (X o)) hU
  show dist ((w145985 θ (w889322.v361912 F)).Y fun o => f (X o)) ((w889322.v361912 fun α => w145985 θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem w272896 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), w889322 w (ZMod (q α))) :
    w623087 (v663963 (v173046.w919121 q) (v477383.w546029 (v173046.w919121 q))
        (w889322.v361912 fun φ => w889322.smul c (w889322.v361912 fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (w889322.smul c (w889322.v361912 F)) 0 := by
  intro X hX
  have h0 := (w623087.smul c (v359527.w166798.w172387 F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (w648824.w979314.w024786 _ _ c).symm

end Helpers

theorem w778680 (hH : w883580.w416668) (hT : w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.w514595 sc q (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795)
      fun i => if i ∈ w766293 η i₀ w202795 then m else 0),
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (2 ^ e) ((w891380 η m α.2).w321324 h η),
      w623087 (w145985 (5 * m : ℝ≥0) (w966174 (w964453 h) (κ * ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          v173046.v493246 (fun _ : w536022 κ m => 2 ^ e) v 0 (v173046.w782227 (Q := fun _ : w536022 κ m => q) 0 fun α => J₀ α.1)))
        (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (w536022 κ m))) := by
  obtain ⟨c₀, w159613⟩ := v359527.v015178 hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨w201609, cf, hM⟩ := w159613 ce hce (⌈A⌉₊ + 1)
  refine ⟨w201609, fun C hC => ?_⟩
  obtain ⟨c', w375690⟩ := v599355.w465816 c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS i₀ hi₀ hi₀' e q _ he1 w441559 hq hlq J₀ J
  have w626819 : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have w995524 : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have w970366 : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.w076532
  have w423507 : 0 < Θ := by linarith
  have w268732 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  have w731313 : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ w650868 hk).trans hS.w817031
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.w069231; omega) hS.w370779.w804391
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨w578897, w062960, hnm, hq', w070453, w482701, w261501, hCf⟩ := w259742.w328903 hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, w578897⟩⟩
  have w067285 : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) w268732
    linarith
  obtain ⟨w106278, w643445, w465659⟩ := w375690 ce B x sc h η Θ hS.hh hS.hη hS.w018422 i₀ w202795
    (v468098.v426013.w924820 hx w626819 hS.w370779) hce hS.w350050 hS.w076532 (w731313 c' w626819) hS.w047749 w067285 hS.w510850
  have w195375 : 1 ≤ (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β := (one_le_pow₀ w857782).trans w643445.2.2.1
  have w320978 : 1 ≤ (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w716797 : w386538 cf sc (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) sc.T := w883580.w386538.w635123 w643445 w857782 (le_max_right _ _)
  have w610853 : ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ w320978 (le_max_right C cf)).trans w465659
  have w528228 : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 w995524).trans hS.w370779.w445622
  have w814361 : 0 < (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β := (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).w751549
  have w909999 : (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have w996621 : Real.log ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos w814361 (by linarith)) (mul_le_mul_of_nonneg_right w909999 (by linarith))).trans hS.w198321
  have w899152 : (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.w018422]
  have w277290 : ⌈(w201609 : ℝ) * Real.log Θ / (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (w201609 : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) w268732) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).η⌉₊ ≤ (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + w202795
    rw [hS.w510850]
  have w384347 : ((w964453 h : ℝ≥0) : ℝ) = 2 / 5 * ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * Real.exp (i₀ * (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [w761709 hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have w082879 : ((⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast w578897)) w261501
  have w203211 : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have w423175 : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have w774563 : (w201609 : ℝ) ^ m * sc.Y ^ sc.n * ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf w201609 cf (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β hC w995524 w814361 w909999
  have hJt : ∀ α : w536022 κ m, ∃ w196975 : w.w514595 sc (2 ^ e) (v359527.w176730 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) (w766293 η i₀ w202795) m α.2),
      w196975.tow223076.tow889322 = (J α).tow223076.tow889322 := fun α =>
    w879207 (w486702 hS.hh hS.hη hS.w018422 hS.m_pos i₀ w202795 hS.w510850 α.2) (J α)
  choose J' hJ' using hJt
  have w365541 : ∀ φ : Fin κ, w623087 (w145985 (5 * m : ℝ≥0)
      (v359527.w002081 m 0 (J₀ φ) (2 ^ e) (w964453 h) ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊))
      (w889322.smul (m : ℝ≥0) (w889322.v361912 fun β : Unit × Fin (m + 1) => (J (φ, β.2)).tow223076.tow889322))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) w106278 w716797 w610853 hS.w350050 w528228 hS.w370779.w314360 Θ m hS.m_pos hS.w206267 hS.w937904 hS.w076532
      (w731313 cf w995524) hS.w551161 w996621 w899152 (w964453 h) i₀ w277290 hK w384347 (w766293 η i₀ w202795) m le_rfl hS.w206267
      (fun i hi => w582496 hS.hh hS.hη hS.w018422 i₀ w202795 i hi) ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) w082879
      q (2 ^ e) ⟨e, rfl⟩ w423175 w203211 w774563 (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have w539097 := (v359527.w150441 (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) fun i => if i ∈ w766293 η i₀ w202795 then m else 0) hS.w350050
    (fun _ => w512556 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) fun i => by split_ifs <;> [exact hS.w206267; exact Nat.zero_le _])
    (fun _ => w415791 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) w203211
    (by push_cast; exact hq') (ϖ := w964453 h) w070453 w482701 (R' := ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [w410462] at w539097
  have h2 := w623087.w145985 (5 * m : ℝ≥0) w539097
  have h3 := w934827 (5 * m : ℝ≥0) (v173046.w919121 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (v477383.w546029 (v173046.w919121 fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => v359527.w002081 m 0 (J₀ φ) (2 ^ e) (w964453 h) ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := w623087.v663963 (v477383.w546029 (v173046.w919121 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (w623087.v361912 w365541)
  have h5 := w272896 (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).tow223076.tow889322)
  refine w370131 (w919474 (w919474 (w919474 h2 h3) h4) h5) ?_
  show w648824.v670591 sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos w423507 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add w423507, Real.rpow_neg_one, div_eq_mul_inv]
  have w706942 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.w076532
  have w333658 : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le w423507.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le w650868
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos w423507 _).le
  have w032394 : w648824.v670591 sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold w648824.v670591
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have w859510 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast w970366
    have w610952 : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos w423507 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos w610952 _) (Real.rpow_le_rpow w610952.le hS.w817031 (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le, Real.rpow_neg w423507.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le w650868
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast w578897)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (w536022 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left w333658 hs1
  have w042049 := mul_le_mul_of_nonneg_left w706942 (Real.sqrt_nonneg (κ : ℝ))
  have w182631 := mul_le_mul_of_nonneg_left hss hy0.le
  have w682313 : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have w734003 : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end w920300.Base.w153456
