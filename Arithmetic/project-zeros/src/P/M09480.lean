module
public import P.M88407
public import P.M15733
public import P.M88267
public import P.M67785
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w690038 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem w380788 {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w132172 : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := w690038 (j := 10) (r := 2000) w650868 hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w463900 : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow w404670 _
  have w246520 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have w619423 : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) w132172
  rw [hsq]
  nlinarith

theorem w331954 {τ h : ℝ} (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : w001460 τ h ≤ 2 := by
  unfold w001460
  have w341115 : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one w242663 hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem w128108 {sc : w816080} {k : ℕ} (hk : k ≤ 6) : w648824.v670591 sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  unfold w648824.v670591
  rw [← Real.rpow_add w404670]
  apply Real.rpow_le_one_of_one_le_of_nonpos w857782
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem w316245 (sc : w816080) (k : ℕ) : 0 < w648824.v670591 sc k ∧ w648824.v670591 sc k ≤ 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos w404670 _, Real.rpow_le_one_of_one_le_of_nonpos w857782 ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end w920300.v193216.w058697

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w067374 {g : w566519} {i₀ kl w202795 k row j : ℕ} {μ : ℝ} (h : w298231 g i₀ kl w202795 k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i := by
  by_contra w713276
  push_neg at w713276
  apply h
  unfold w298231
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, w713276 i hi]
  · rfl

theorem w618875 {w : w883580.w178017} {sc : w816080} {g : w566519} {i₀ kl w202795 m q : ℕ} [NeZero q] (hK : i₀ + w202795 ≤ g.K)
    (hs : w332475 w sc g i₀ kl w202795 m q) (d row : ℕ) :
    ∃ ζ : w551197 w sc q (w958551 g i₀ kl w202795 m d row), w648824.w464626 ζ := by
  obtain ⟨hst, hon, hle⟩ := w002319 (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, w254759⟩ := w036835 (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ w713276 => ?_)).2
  · exact (hle j μ).trans (by rcases w254759 j μ with h | h <;> simp [h])
  · exact w067374 fun h0 => w713276 (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem w429036 {w : w883580.w178017} {sc : w816080} {g : w566519} {i₀ kl w202795 m k q κ : ℕ} [NeZero q] (hK : i₀ + w202795 ≤ g.K)
    (w815056 : k ≤ m) (hs : w332475 w sc g i₀ kl w202795 m q) (β : w536022 κ k) :
    ∃ ζ : w551197 w sc q (w437361 g i₀ kl w202795 β), w648824.w464626 ζ := by
  obtain ⟨hst, hon, w254759⟩ := w036835 (kl := kl) (row := β.2) hK (n := m) (k := k) w815056
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ w713276 => w067374 w713276)).2
  rcases w254759 j μ with h | h <;> simp [w472239, h]

theorem w147288 {w : w883580.w178017} {sc : w816080} {g : w566519} {i₀ kl w202795 m k q κ : ℕ} [NeZero q] (hK : i₀ + w202795 ≤ g.K)
    (w815056 : k ≤ m) (hs : w332475 w sc g i₀ kl w202795 m q) (β : w536022 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.w514595 sc Q₀ (w437361 g i₀ kl w202795 β)) := by
  obtain ⟨hst, hon, w254759⟩ := w036835 (kl := kl) (row := β.2) hK (n := m) (k := k) w815056
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ w713276 => w067374 w713276)).1 Q₀ h₁ h₂
  rcases w254759 j μ with h | h <;> simp [w472239, h]

theorem w880731 (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem w259421 {w : w883580.w178017} {sc : w816080} {g : w566519} {κ m N Q q' i₀ kl w202795 : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (w536022 κ m → ℤ)} {ξ : w889322 w (w799124 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + w202795 ≤ g.K) (hT : w648824.w841544 sc)
    (w080981 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w034466 : w332475 w sc g i₀ kl w202795 m Q) (hsq : w332475 w sc g i₀ kl w202795 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : v477383.v974137 ξ S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : w536022 κ m, w551197 w sc Q (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
      Le (w137588 (𝓔 := 𝓔) (N₁ := Q)) ξ (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : w536022 κ k, w551197 w sc q' (w437361 g i₀ kl w202795 β), (∀ β, w648824.w464626 (ζ β)) →
      Le (w275601 (k := k) 𝓔 N (N₁ := q')) ξ
        (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : w536022 κ m, w551197 w sc Q (w958551 g i₀ kl w202795 m d α.2), (∀ α, w648824.w464626 (ζ α)) →
      Le (w137588 (𝓔 := 𝓔) (N₁ := Q)) ξ (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
        (δ₀ + d * (δ₁ + e + Λ * w001460 τ S + 2 * (5 * m * (w648824.v670591 sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact v477383.w879698 (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with w082246
    have w453312 : k + (d + 1) = m := by omega
    have w815056 : k < m := by omega
    choose ζ₁ hζ₁ using fun α : w536022 κ m => w618875 (kl := kl) hK w034466 d α.2
    choose ζ₂ hζ₂ using fun β : w536022 κ k => w429036 (kl := kl) hK w815056.le hsq β
    have w473606 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := w264084 (ih (by omega) ζ₁ hζ₁) (hk k w815056 ζ₂ hζ₂) hM w242663 hτ₁ w473606
    have h2 := v477383.w958393 h1
      (w480042 w453312 hmn hK hT w080981 hcard w034466 hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine v477383.w879698 h2 (le_of_eq ?_)
    push_cast
    ring

end w920300.v193216.w058697

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

def w972035 (C c : ℕ) : Prop :=
  ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (w877402 𝓔 N) ∧
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R))
            (w648824.v670591 sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : w536022 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q (w437361 g i₀ kl w202795 α))) →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
              (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) (C * r ^ 2 * √(ε * κ))

def w876603 (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {ε Θ : ℝ} {κ m k N w990750 q' : ℕ} [NeZero N] [NeZero w990750] [NeZero q']
      {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl w202795 : ℕ} {δ : ℝ},
    w111917 c sc g → w648824.w841544 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (w877402 𝓔 N) →
    (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (w877402 w563352 w990750) → w563352.Nonempty →
    (∀ x α, |(w877402 w563352 w990750 x α : ℝ)| ≤ w990750 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ w990750 →
    v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) →
    v477383.w623087 (w954675 (w := w) w563352 w990750 ϖ R) (v477383.w062687 (5 * k : ℝ≥0) id (w204465 w563352 w990750 ϖ R)) (w648824.v670591 sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : w536022 κ k, w551197 w sc q' (w437361 g i₀ kl w202795 β), (∀ β, w648824.w464626 (ζ β)) →
    Le (w137588 (𝓔 := w563352) (N₁ := q')) (w204465 (w := w) w563352 w990750 ϖ R)
      (w889322.smul (5 * k : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)) δ →
    Le (w275601 (k := k) 𝓔 N (N₁ := q')) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)))
      (C₁ * (δ + (m + 1) * w648824.v670591 sc 7))

theorem w801966 {w929030 cF w954241 w229224 C K₀ c : ℕ} (hFs : w972035 w929030 cF) (hrank : w876603 w954241 w229224)
    (hCF : w929030 ≤ C) (w784561 : w954241 ≤ C) (hcF : cF ≤ K₀) (hcR : w229224 ≤ K₀) (w754179 : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (w821773 : (1 : ℝ) ≤ C) {w : w883580.w178017} {sc : w816080} {g : w566519} (hR : w111917 K₀ sc g)
    (w927910 : (g.β * sc.T) ^ cF ≤ sc.G) (w622200 : sc.G ^ cF ≤ sc.ω.Λ) (hT : w648824.w841544 sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (w316566 : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (w169478 : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (w394628 : (m : ℝ) ≤ Θ) (w263410 : (κ : ℝ) ≤ Θ) (w886349 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (w641282 : (C : ℝ) ≤ Θ) (w774032 : Θ ^ K₀ ≤ sc.T)
    (w261925 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ} (w794563 : kl ≤ i₀) (w407437 : i₀ + w202795 ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (w550424 : w202795 = ⌈Real.log 2 / g.η⌉₊)
    (w171090 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    (hinj : Function.Injective (w877402 𝓔 N)) (w240261 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (w587115 : Real.log N ≤ Θ) (w665134 : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (w043364 : (R : ℝ) ≤ ϖ * sc.T)
    (hM : v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (w633110 : ((w929030 : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : w332475 w sc g i₀ kl w202795 m N₁)
    (w578897 : 1 ≤ k) (w815056 : k < m)
    (ζ : ∀ β : w536022 κ k, w551197 w sc N₁ (w437361 g i₀ kl w202795 β)) (hζ : ∀ β, w648824.w464626 (ζ β)) :
    Le (w275601 (k := k) 𝓔 N (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)))
      (w954241 * ((w929030 : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * w648824.v670591 sc 7)) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have w038255 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have w846707 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr w404670).ne'
  have w342257 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one w404670.le
    rw [← ht] at h
    nlinarith only [h, sc.w487912]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ w404670.le w038255 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) w342257 a⟩
  obtain ⟨w990750, w624311⟩ : ∃ w990750 : ℕ, w990750 = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero w990750 := ⟨by rw [w624311]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ w846707)⟩
  have w701880 : (N₁ : ℝ) * sc.T ^ K₀ ≤ w990750 := by
    rw [w624311]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have w437788 : (w990750 : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [w624311]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have w837573 : (k : ℝ) ≤ m := by exact_mod_cast w815056.le
  have w929493 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w896118 : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le w169478 w929493
  have w990521 : (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact w821773 | exact w815056.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact w857782 | omega
      _ ≤ N := hN₁
  have w854016 : (w990750 : ℝ) ≤ N := by
    refine le_trans ?_ w990521
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w821773) (one_le_pow₀ w896118))
        (one_le_pow₀ w857782)
    calc (w990750 : ℝ) ≤ (w990750 : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have w327706 : Real.log w990750 ≤ Θ := (Real.log_le_log (w880731 w990750) w854016).trans w587115
  have w126547 : ((w929030 : ℝ) / ε) ^ k * sc.T ^ cF ≤ w990750 :=
    w633110.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)) w701880)
  have w497246 : (w929030 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) w641282
  have w555389 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ w650868 hcF).trans w774032
  obtain ⟨w563352, w041944, w411925, w786317, w522728⟩ := hFs w sc g (w883580.w111917.mono hcF hR) w927910 w622200 hT ε Θ k κ hε w316566 hη hκ
    (w815056.le.trans hmn) (w837573.trans w394628) w263410 w886349 hY hΘ w497246 w555389 ϖ i₀ kl w202795 w794563 w407437 hϖ w550424 w171090 w990750 w126547 w327706 k w578897
    le_rfl
  have w024255 : (ϖ : ℝ) * Θ ^ w929030 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w650868 hCF) ϖ.2) hR1
  obtain ⟨w686254, w839388⟩ := w522728 R w024255 w043364
  have w618666 : (N₁ : ℝ) * sc.T ^ 10 ≤ w990750 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w754179) (by positivity)) w701880
  have w424746 := w839388 N₁ w618666 w633110 (fun β Q₀ _ h₁ h₂ => w147288 w407437 w815056.le hs β Q₀ h₁ h₂) ζ hζ
  have w655836 : ∀ x α, |(w877402 w563352 w990750 x α : ℝ)| ≤ w990750 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (w786317 x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ w896118 hCF) (by positivity) (by positivity)
  exact hrank C K₀ w784561 hcR (w := w) (𝓔 := 𝓔) (w563352 := w563352) hR hT hε hκ w394628 w263410 hΘ w641282 w774032 hϖ hR1 w043364 hinj w240261 w587115
    w665134 w261925 w578897 w815056 w411925 w041944 w655836 w990521 w701880 hM w686254 (by positivity) ζ hζ w424746

end w920300.v193216.w058697

namespace w920300.v193216.w058697

theorem w395716 {w929030 w954241 w327192 C m : ℕ} {s w586233 w727708 e2 sq w374330 : ℝ}
    (hC : 2 * (w929030 : ℝ) + 2 * ((w954241 : ℝ) + w327192) * ((w929030 : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (w726358 : 0 ≤ w586233) (w509558 : w586233 ≤ 1) (w911673 : 0 ≤ w727708 * sq) (w458281 : w727708 * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ w374330) (w976560 : w374330 ≤ 2) :
    2 * ((w929030 : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((w954241 : ℝ) + w327192) * ((w929030 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * w586233) + w586233 +
      100 * m * w374330 + 2 * (5 * m * (w727708 * sq)))) + 2 * (5 * m * (e2 * sq)) + w586233 + 100 * m * w374330 ≤
      C * m ^ 3 * s + w586233 := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have w304552 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have w078760 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have w555566 : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right w078760 hs0
  have w734682 : (0 : ℝ) ≤ w929030 := Nat.cast_nonneg _
  have w751257 : (0 : ℝ) ≤ (w954241 : ℝ) + w327192 := by positivity
  have a1 : (w929030 : ℝ) * ((m : ℝ) ^ 2 * s) ≤ w929030 * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left w555566 w734682
  have w040480 : (m : ℝ) * ((m + 1) * w586233) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((w929030 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * w586233) ≤ ((w929030 : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 w751257
  have a3 : (m : ℝ) * w586233 ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have w560602 : (m : ℝ) ^ 2 * w374330 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have w531508 : (m : ℝ) ^ 2 * (w727708 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have w142267 : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * w374330 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have w966046 : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have w046811 := mul_le_mul_of_nonneg_right hC w966046
  nlinarith

end w920300.v193216.w058697
