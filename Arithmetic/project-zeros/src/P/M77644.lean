module
public import P.M48164
public import P.M43040
public import P.M44202
public import P.M01626
public import P.M81169
public import P.M04517
public import P.M59184
public import P.M73837
public import P.M67763

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w142571
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.v359527

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem w488947 {K : Type} [Field K] {W : w058570 K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (w131897 → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : w131897 → σ → ZMod m => w381257 Finset.univ (fun α => θ • w851296 W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [w058570.v050755, w058570.w648701, ← w058570.v050755, ← w058570.v050755, w093033,
    hy g E hE]
  congr 1
  refine w660159 fun α _ => ?_
  rw [smul_comm, w700113 g (Loc.w966344 hE.1 fun o o' h => by rw [h])]
  rfl

private theorem w168944 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {Z : w131897 → Γ}
    {Z' : w131897 → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : w521195 N) (w945698 : v050344 Z N) (hu : v050344 Z' u) : w530770 N u = 0 := by
  have e := w368836.w627729 h hN w945698 (v887503.w918122 Z') hu
  rwa [w360789, w468558] at e

private theorem w408665 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {Z : w131897 → Γ}
    {Z' : w131897 → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : w521195 N) (w945698 : v050344 Z N) (ha : v050344 Z' a)
    (hM : v050344 Z' M) (hy : v050344 Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : v050344 Z' (M ⊞₂ y) := w181844.w005887 hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : w530770 y (N ⊞₂ M) ≤ w530770 y N + w530770 y M := by
      rw [w044525 y (N ⊞₂ M), w368836.w627729 h hN w945698 hM hy, w044525 y N,
        w168944 h hN w945698 hy, w044525 M y]
      linarith
    have c2 : w530770 N (y ⊞₂ M) ≤ w530770 N y + w530770 N M := by
      rw [w168944 h hN w945698 (w181844.w005887 hy hM), w168944 h hN w945698 hy,
        w168944 h hN w945698 hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [w661912, w661912 M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.w865419 c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [w661912 y M]
  rw [s1]
  have c1 : w530770 a (N ⊞₂ (M ⊞₂ y)) ≤ w530770 a N + w530770 a (M ⊞₂ y) := by
    rw [w044525 a (N ⊞₂ _), w368836.w627729 h hN w945698 hz ha, w044525 a N,
      w168944 h hN w945698 ha, w044525 (M ⊞₂ y) a]
    linarith
  have c2 : w530770 N (a ⊞₂ (M ⊞₂ y)) ≤ w530770 N a + w530770 N (M ⊞₂ y) := by
    rw [w168944 h hN w945698 (w181844.w005887 ha hz), w168944 h hN w945698 ha, w168944 h hN w945698 hz]
    norm_num
  exact Top.w865419 c1 c2

private theorem w637236 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {Z : w131897 → Γ}
    {Z' : w131897 → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : w521195 N) (w945698 : v050344 Z N) (hu : v050344 Z' u)
    (w573381 : v050344 Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [w661912 N u, w661912 N v]
  refine w867172 ?_
  rw [w168944 h hN w945698 (w181844.w005887 hu w573381), w168944 h hN w945698 hu, w168944 h hN w945698 w573381]
  norm_num

private theorem w377694 {K : Type} [Field K] (W : w058570 K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : w131897 → ∀ α, Γ α} (w512847 : w369767 Z) (θ : ℝ≥0) :
    w392675 W (fun α o => Z o α) (fun _ => θ) = θ • w851296 W Z := by
  have hI := (w834876 (E := fun α o => Z o α)).1 w512847
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, w568908, w231015 W hI.2 fun α => (hI.1 α).1]

theorem w126179 {K : Type} [Field K] {W : w058570 K} (w998271 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {w849025 w870515 : w131897 → σ → ZMod m} {T : w131897 → ∀ α, Fin (q α / m)}
    (hE : w369767 (fun o => (w849025 o, w870515 o))) (w460386 : Indep (fun o => (w849025 o, w870515 o)) T) (w399454 : w369767 (v908891 w870515 T))
    {x y : (w131897 → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => w849025 o + w870515 o) ⊞₂ (w381257 Finset.univ (fun α => θ • w851296 c.W' fun o => w870515 o α) ⊞₂ y w870515))
        (x w849025 ⊞₂ (w381257 Finset.univ (fun α => θ • w851296 c.W' fun o => w870515 o α) ⊞₂ y w870515)) =
      dist (c.v133105 (x (fun o => w849025 o + w870515 o)) ⊞₂
          (w392675 W (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.v133105 (y w870515)))
        (c.v133105 (x w849025) ⊞₂ (w392675 W (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.v133105 (y w870515))) := by
  classical
  obtain ⟨w960456, w379526, -⟩ := w250976.1 hE
  obtain ⟨-, w000959, w029736⟩ := w250976.1 w399454
  set Z' : w131897 → (σ → ZMod m) × (σ → ZMod m) := fun o => (w849025 o, w870515 o) with hZ'
  have hind : Indep T Z' := w460386.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : w369767 fun ω α => v908891 (fun o => w870515 o α) (fun o => T o α) ω := w063112.w523873 w399454 e
  have w903072 := (w834876 (E := fun α => v908891 (fun o => w870515 o α) (fun o => T o α))).1 hP
  have hM : w381257 Finset.univ (fun α => θ • w851296 c.W' fun o => w870515 o α) = θ • w851296 c.W' w870515 :=
    w377694 c.W' w379526 θ
  have w286148 : w392675 c.W' (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ) =
      θ • w851296 c.W' w870515 ⊞₂ θ • w851296 c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, w568908, w231015 c.W' w903072.2 fun α => (w903072.1 α).1]
    have e2 : w851296 c.W' (fun ω α => v908891 (fun o => w870515 o α) (fun o => T o α) ω) = w851296 c.W' (v908891 w870515 T) :=
      w715882 (w733382 (v908891 w870515 T) fun p α => (p.1 α, p.2 α))
        (w733382 (fun ω α => v908891 (fun o => w870515 o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (w878789 w029736).1, w658576]
  have w469378 : w521195 (θ • w851296 c.W' T) := w521195.smul (w386961 w000959.1) θ
  have w945698 : v050344 T (θ • w851296 c.W' T) := w181844.w979112 (w866599 w000959.1) θ
  have hMf : v050344 Z' (θ • w851296 c.W' w870515) :=
    v050344.mono (w181844.w979112 (w866599 w379526.1) θ) (w733382 Z' Prod.snd)
  have hyf : v050344 Z' (y w870515) := v050344.mono (Eqv.v062926 hy w379526) (w733382 Z' Prod.snd)
  have hx0 : v050344 Z' (x w849025) := v050344.mono (Eqv.v062926 hx w960456) (w733382 Z' Prod.fst)
  have hx1 : v050344 Z' (x fun o => w849025 o + w870515 o) :=
    v050344.mono (Eqv.v062926 hx (w657994.w082672 hE)) (w733382 Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (v908891 (fun o => w870515 o α) (fun o => T o α)) := fun α => (w903072.1 α).1
  rw [← w124370 W c hLP, ← c.w046540, ← c.w046540, ← c.w046540, c.w188693.dist_eq, w286148, hM,
    w408665 hind w469378 w945698 hx1 hMf hyf, w408665 hind w469378 w945698 hx0 hMf hyf,
    w637236 hind w469378 w945698 (w181844.w005887 hx1 (w181844.w005887 hMf hyf))
      (w181844.w005887 hx0 (w181844.w005887 hMf hyf))]

theorem w655912 {K : Type} [Field K] (W : w058570 K) (w998271 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : w131897 → ∀ α, ZMod (q α)} {w870515 : w131897 → σ → ZMod m} {T : w131897 → ∀ α, Fin (q α / m)} (hX : w369767 X)
    (w399454 : w369767 (v908891 w870515 T))
    (w959469 : w380137 (fun α => v908891 (fun o => X o α) (v908891 (fun o => w870515 o α) (fun o => T o α))))
    (hc : ∀ α, v780494 (fun o => w136914 (fun o => X o α) o ≠ w136914 (fun o => w870515 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (w125084 : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (w392675 W (fun α o => X o α) (fun _ => θ)) (w392675 W (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have w111153 : ∀ α, w369767 fun o => X o α := ((w834876 (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : w369767 fun ω α => v908891 (fun o => w870515 o α) (fun o => T o α) ω := w063112.w523873 w399454 e
  have hPα := ((w834876 (E := fun α => v908891 (fun o => w870515 o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (w851296 W fun o => X o α) (w851296 W (v908891 (fun o => w870515 o α) (fun o => T o α))) ≤
      2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have w081952 : w369767 (fun o (_ : Unit) => X o α) :=
      w063112.w523873 (w111153 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have w133356 : w369767 (v908891 (fun o (_ : Unit) => w870515 o α) (fun o (_ : Unit) => T o α)) :=
      w063112.w523873 (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast w125084 α) (by positivity)
    have h := w883580.v265048.w029789 (σ := Unit) (q := fun _ => q α) W w081952 (m := m) w133356 (fun _ => hc α) h1
    have e1 : w851296 W (fun o (_ : Unit) => X o α) = w851296 W fun o => X o α :=
      w715882 (w733382 (fun o => X o α) fun a (_ : Unit) => a) (w733382 (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : w851296 W (v908891 (fun o (_ : Unit) => w870515 o α) (fun o (_ : Unit) => T o α)) =
        w851296 W (v908891 (fun o => w870515 o α) (fun o => T o α)) :=
      w715882 (w733382 (v908891 (fun o => w870515 o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (w733382 (v908891 (fun o (_ : Unit) => w870515 o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (w392675 W (fun α o => X o α) (fun _ => θ)) (w392675 W (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • w851296 W fun o => X o α) (θ • w851296 W (v908891 (fun o => w870515 o α) (fun o => T o α))) := w121177 _ _ _
    _ = ∑ α, (θ : ℝ) * dist (w851296 W fun o => X o α) (w851296 W (v908891 (fun o => w870515 o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => w889043 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * w001460 ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem w639899 {sc : w816080} (hT : w648824.w841544 sc) {m : ℕ}
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
  have w000959 : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have w857782 : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← w000959]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, w001460 ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have w846707 : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have w094685 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have w767044 : 0 ≤ Real.log (q α) := Real.log_nonneg w094685
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans w857782
    have w341115 : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w846707 ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have w728137 : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh w767044 (by positivity)
    have w569093 : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have w661768 : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have w660186 : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold w001460
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := w617200.trans w857782
  have w425588 : (θ : ℝ) ≤ 1 / u := hθ.trans w857782
  have hs0 : 0 ≤ ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold w001460; positivity
  have w809874 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * w001460 ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul w425588 (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end w920300.w142571
