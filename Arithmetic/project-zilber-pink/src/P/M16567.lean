module

public import P.M74475
public import P.M93944
public import P.M34624
public import P.M31256
public import P.M38292
public import P.M07785
public import P.M88122
public import P.M71103
public import P.M01722
public import P.M50030
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

private def w241785 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (w557112 : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : w327685 z R) :
    w904492.v999155 A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using w557112
    | cast v => simpa using D.det v
  w560302 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.w560302 fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem w139746 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ ∑ v, w225675 (D.z v) := by
  let D' : w904492.v999155 A.M k :=
    { g := D.g, det := D.det, w560302 := D.w560302, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => w080701.w936444.w253190 }
  have w181890 : D'.w492462 = 0 := by simp [w904492.v999155.w492462, D']
  have hm : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have w829029 : w225675 (D'.v565840.v892529 p).w219048 ≤ 0 := by
    have h := w668174.w257955 (D'.w093978 hp)
    rwa [w181890, Nat.cast_zero] at h
  have w850081 : (D'.v565840.v892529 p).v463997 = 0 := by
    rw [D'.w818702 hp]
    simp [D', w560912.w745794]
  have hsq := w560912.w643623 hm (D'.v565840.v892529 p)
  have h0 : w225675 (D'.v565840.v892529 p) = 0 := by
    have hc0 : w225675 (D'.v565840.v892529 p).w219048 = 0 := le_antisymm w829029 (w603083 _)
    rw [hc0, w850081] at hsq
    have h2 : w225675 (D'.v565840.v892529 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := w904492.w477901 D D' rfl p hp
  calc w225675 (D.v565840.v892529 p) ≤ dist (D.v565840.v892529 p) (D'.v565840.v892529 p) + w225675 (D'.v565840.v892529 p) := w080701.w565168.w881970 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, w225675 (D.z v) := rfl

private theorem w522588 {A : v746865} {T : ℝ} {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772]
    (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772) (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T)
    (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (U : w131897 → ℤ) (hU : w704569 U T₁) (P : Nat.Primes) :
    ∃ w760178 : w036615, w225675 (w760178.top A.tow058570) ^ 2 ≤ 3 * T ∧
      A.w420401 P (w760178.top A.tow058570) ⊞₂ A.w420401 P (w760178.v480196 A.tow058570) = 0 ∧
      ∀ u : ℤ, A.w420401 P (w851296 A.tow058570 T₁) ⊞₂
        A.w420401 P (w851296 A.tow058570 fun ω => (v156606 X (fun ω => u * U ω) ω, T₀ ω)) = A.w420401 P (w760178.top A.tow058570) := by
  classical
  obtain ⟨w760178, w421561, -⟩ := w369767.w503276 w029736 (v724198.w873154 w029736.1)
  have w404670 : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨w760178, ?_, ?_, ?_⟩
  · rw [w036615.Is.top w421561, w761826 w029736.1]
    refine (w340130 w029736.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × w743383 × w700772)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [w404670]
    · have hc : (Fintype.card (ZMod N × w743383 × w700772) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have w694113 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [w694113]
        have w918091 : (0 : ℝ) ≤ (Fintype.card w743383 : ℝ) := by positivity
        have w860464 : (0 : ℝ) ≤ (Fintype.card w700772 : ℝ) := by positivity
        have w595136 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul w796717 w882960 w860464 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × w743383 × w700772)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.w420401 P (w760178.top A.tow058570) = w760178.top (A.res P) := by
      rw [w036615.Is.top w421561, w036615.Is.top w421561, w405871 P w029736.1]
    have hneg : A.w420401 P (w760178.v480196 A.tow058570) = w760178.v480196 (A.res P) := by
      unfold w036615.v480196 w457746
      rw [w484024]
      congr 1
      exact v746865.w576876 A P (w497121 _)
    rw [htop, hneg, w903466.w661912]
    exact w352282.v431133 w760178
  · intro u
    have hE : w369767 (v908891 (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := w063112.w523873 w029736 (Equiv.prodAssoc (ZMod N) w743383 w700772).symm
      exact h
    obtain ⟨w076856, w857782, hind⟩ := w250976.1 hE
    let f : w700772 → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : w700772 → (ZMod N × w743383) ≃ (ZMod N × w743383) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl w743383)
    obtain ⟨w388665, w413901⟩ := Indep.w381272 w076856 hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (v156606 X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, v156606, hf ω]
    rw [hY] at w388665 w413901
    rw [w405871 P w857782.1, w405871 P w388665.1, w036615.Is.top w421561, w405871 P w029736.1,
      ← (w878789 (W := A.res P) w413901.symm).1]
    apply w715882
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [v156606, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [v156606, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

theorem w363624 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (w693917 : V none = w136914 X)
    (w846249 : ∀ a, w704569 (V (some (.inl a))) T₀) (hV₁ : ∀ b', w704569 (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (w842731 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (w866242 : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.w953472 ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (w069565 : ∀ v, v780494 (fun ω => w136914 (v156606 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      w136914 X ω + ul v * V (some (.inr j)) ω) ≤ w453407)
    {θ : ℝ} (hθ : 0 < θ) (w663229 : θ ≤ 1) (w502249 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * w280600 w139207 T ≤ q) (v : ZMod P) :
    v166931 P D.v565840 v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have w578897 : 1 ≤ k := le_trans (by norm_num) hk
  have w532320 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w404670 : (0 : ℝ) ≤ T := by linarith only [hT]
  have w354103 : (0 : ℝ) ≤ w139207 := by linarith only [w342570]
  have w971163 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have w094699 : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have w446405 : 0 ≤ e₁ := by
    have w316566 : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have w053627 : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h w053627, hε, w532320]
    obtain ⟨P', hP', hQ⟩ := v052466.w953472.exists ω (w833458 ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) w316566
    obtain ⟨E, hE⟩ := w058702 P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨w957052, w184633, w815141, w427098, hneg⟩ := w992414 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369
    hint hk w328243 (by linarith only [hlo]) hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ
  obtain ⟨y, -, w110784, w590547, w286368, w418273⟩ := w302474 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369
    hint hk w328243 hlo hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ X T₀ T₁ w029736 hN w796717 w882960
    w693917 w846249 hV₁
  have w167635 := fun v : ZMod P => w282327 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369
    hint hk w328243 hlo hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ X T₀ T₁ w029736 hN w796717 w882960
    w693917 w846249 hV₁ (ul v) (w842731 v) (hv' v) (w069565 v)
  choose x _ w314189 hxd hxn w625241 using w167635
  obtain ⟨w760178, w421561, w618193, w842139⟩ := w522588 (A := w.A) X T₀ T₁ w029736 hN w796717 w882960 (V (some (.inr j))) (hV₁ j) P
  have w354181 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold w400455 w176568
    positivity
  have w032394 : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T + 10 * w139207 ^ 2 * T + 1 ≤
      w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold w522369
    linarith only [w354181]
  have w340468 : (1 : ℝ) ≤ w139207 * T := by nlinarith only [w342570, hT]
  have w058584 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [w532320]
  have w288196 : (w004295 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [w004295, Matrix.det_fin_two_of]
  have w854659 : ∀ v, D.g v 0 0 * w004295 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * w004295 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [w004295, w320320]
  have w672845 : ∀ v : ZMod P, (w320320 (ul v)).det ≠ 0 := by
    intro v
    simp [w320320, Matrix.det_fin_two_of]
  have w416524 : ∀ (v : ZMod P) w', D.g w' 0 0 * w320320 (ul v) 0 1 ≠ D.g w' 0 1 * w320320 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast w866242 v w'
    simp only [w320320, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let w120109 := w241785 D (w004295 OnePoint.infty) w288196 w854659 y (w280600 w139207 T) w110784
  let w385141 : ZMod P → w904492.v999155 w.A.M (k + 1) := fun v =>
    w241785 D (w320320 (ul v)) (w672845 v) (w416524 v) (x v) (w280600 w139207 T) (w314189 v)
  have hgi : ∀ w' : Fin k, w120109.g w'.castSucc = D.g w' := fun w' => by simp [w120109, w241785]
  have hzi : ∀ w' : Fin k, w120109.z w'.castSucc = D.z w' := fun w' => by simp [w120109, w241785]
  have w384496 : ∀ w' : Fin k, w120109.R w'.castSucc = D.R w' := fun w' => by simp [w120109, w241785]
  have w247319 : ∀ v (w' : Fin k), (w385141 v).g w'.castSucc = D.g w' := fun v w' => by simp [w385141, w241785]
  have w525928 : ∀ v (w' : Fin k), (w385141 v).z w'.castSucc = D.z w' := fun v w' => by simp [w385141, w241785]
  have w666257 : ∀ v (w' : Fin k), (w385141 v).R w'.castSucc = D.R w' := fun v w' => by simp [w385141, w241785]
  have w353677 : w120109.g (Fin.last k) = w004295 OnePoint.infty := by simp [w120109, w241785]
  have w110577 : w120109.z (Fin.last k) = y := by simp [w120109, w241785]
  have w486861 : w120109.R (Fin.last k) = w280600 w139207 T := by simp [w120109, w241785]
  have hgl : ∀ v, (w385141 v).g (Fin.last k) = w320320 (ul v) := fun v => by simp [w385141, w241785]
  have w147078 : ∀ v, (w385141 v).z (Fin.last k) = x v := fun v => by simp [w385141, w241785]
  have w428503 : ∀ v, (w385141 v).R (Fin.last k) = w280600 w139207 T := fun v => by simp [w385141, w241785]
  have w804978 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w094699
  have w814044 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163
  have w888618 : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have w477470 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have w759996 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [w804978, w814044]; exact w502249
  have hsq := Real.sq_sqrt w957052
  have hs0 := Real.sqrt_nonneg (w808611 n b)
  have w393578 : 0 ≤ (k : ℝ) ^ 2 * w139207 * T := by positivity
  have hz2 : ∀ w', w225675 (D.z w') ^ 2 ≤ w808611 n b + 3 * w139207 * T * e₁ := by
    intro w'
    have h2 : w225675 (D.z w') ^ 2 ≤ (√(w808611 n b) + e₁) ^ 2 := pow_le_pow_left₀ (w603083 _) (w815141 w') 2
    have h3 := mul_le_mul_of_nonneg_right w184633 w446405
    have h4 := mul_le_mul_of_nonneg_right he₁ w446405
    have h5 : w139207 * e₁ * 1 ≤ w139207 * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg w354103 w446405)
    nlinarith only [h2, hsq, h3, h4, h5]
  have w808970 : ∀ w', (k : ℝ) ^ 2 * w225675 (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * w808611 n b +
      w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * w139207 * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by
      nlinarith only [w393578, w446405]
    nlinarith only [h1, h2, w032394, w354103, w404670]
  have w801486 : 0 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [w446405]
      positivity
    nlinarith only [this, w032394, w354103, w404670]
  have w423081 : w225675 (D.v565840.v892529 (0, 1)) ≤ k * (w139207 * T + e₁) := by
    refine (w139746 D (by simp)).trans ?_
    calc ∑ w', w225675 (D.z w') ≤ ∑ w587881 : Fin k, (w139207 * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (w815141 w').trans (by linarith only [w184633])
      _ = k * (w139207 * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * w225675 (D.v565840.v892529 (0, 1)) ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (w139207 * T)) ≤ 300 * ((k : ℝ) ^ 2 * w139207 * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right w058584 (by positivity : (0 : ℝ) ≤ w139207 * T), w393578]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * w139207 * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right w058584 w446405
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (w139207 * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, w340468]
      nlinarith only [h3, h4, w446405, w393578]
    have w911673 : 100 * ((k : ℝ) ^ 2 * w139207 * T) * e₁ + 300 * ((k : ℝ) ^ 2 * w139207 * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by ring
    nlinarith only [w423081, h1, h2, w911673, w032394, w354103, w404670]
  have w502788 := w427098
  have w896121 := w418273 w120109 hgi hzi w384496 w353677 w110577 w486861
  rw [← w804978] at w896121
  have w920957 : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (w604244 n (b none) +
      w501510 n (fun a : σ₀ => b (some (.inl a)))) - w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      w225675 ((w385141 v).v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
    intro v
    rw [w814044]
    exact w625241 v (w385141 v) (w247319 v) (w525928 v) (w666257 v) (hgl v) (w147078 v) (w428503 v)
  have w917417 : -(k * (hi.toNNReal : ℝ) * (w501510 n (fun b' : σ₁ => b (some (.inr b'))) +
      (w604244 n (b none) + w501510 n (fun a : σ₀ => b (some (.inl a)))))) -
      w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', w530770 (D.z w') (w760178.v480196 w.A.tow058570) := by
    rw [w804978]
    set M := w501510 n (fun b' : σ₁ => b (some (.inr b'))) +
      (w604244 n (b none) + w501510 n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', w530770 (D.z w') (w760178.v480196 w.A.tow058570) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ w587881 : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg w760178 w421561 w'
    have h1 := mul_le_mul_of_nonneg_left hsum w094699
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by
      have w166399 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [w446405]
        positivity
      have h3 : hi * (k : ℝ) ≤ w139207 * (k : ℝ) ^ 2 :=
        mul_le_mul hhi w058584 (by positivity) w354103
      have hpos : 0 ≤ w139207 * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 w166399, hpos]
    nlinarith only [h1, h2, w032394, w354103, w404670]
  have key := w680274 (A := w.A) P w578897 D w120109 w385141 hgi hzi w384496 w247319 w525928 w666257 w888618 w477470 hθ w663229 w759996
    (fun v => w851296 w.A.tow058570 fun ω => (v156606 X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul w618193 (fun v => w842139 (ul v)) hq x w110784 w314189 w353677 w110577 w486861 hgl w147078 w428503 w590547 hxd w801486 w808970 w502788 w896121
    w920957 w917417 w286368 hxn hδ v
  rw [w804978, w814044] at key
  exact key

end w883580
