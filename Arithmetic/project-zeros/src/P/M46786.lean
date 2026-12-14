module
public import P.M46995
public import P.M00577
public import P.M57454
public import P.M37129
public import P.M91437
public import P.M58749
public import P.M66721

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857 w920300.w506615

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

private theorem w313693 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    w029659 r (w883580.Cone.w398937 1 X) (w883580.Cone.w398937 1 Y) i = w883580.Cone.w398937 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [w029659, w883580.Cone.w398937]
  split_ifs <;> simp

private theorem w393157 {X Y : ℝ → ℝ≥0} (hX : w642689 X) (hY : w642689 Y) :
    w192414 1 (w029659 r (w883580.Cone.w398937 1 X) (w883580.Cone.w398937 1 Y)) := by
  intro i
  rw [w313693]
  obtain ⟨hXm, w554734, hBX⟩ := hX
  obtain ⟨w556062, w227202, w166854⟩ := hY
  refine w883580.Cone.w447364 ((hXm.const_smul _).add w556062) ⟨(r - (i : ℕ)) • w554734 + w227202, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (w166854 μ)

private theorem w047249 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ w883580.Cone.w521941 p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem w913964 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : w228079 r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = w883580.Cone.w398937 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, w908345 (w112503 a (μ k)) (U k) i =
      w883580.Cone.w398937 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • w868153 (U k)) := by
  funext m x
  simp only [Finset.sum_apply, w908345, w112503, ha, w883580.Cone.w398937]
  split_ifs <;> simp [Finset.sum_apply]

private theorem w127115 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • w868153 (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • w868153 (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • w868153 (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem w061442 (hW : w883580.w356041) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, w642689 (ω v)) (hc : ∀ v, w642689 (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p ∧ ∃ lam : ℝ≥0, v364617 p (w868153 (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, w883580.Cone.w521941 p 1 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)) i)
        (w029659 r (w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k))) (w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))) i) ≤ δ) ∧
      (∀ v, w883580.Cone.w521941 p 1 (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k))) ≤ δ) ∧
      (∀ v, w883580.Cone.w521941 p 1 (w883580.Cone.w398937 1 (c v)) (w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → w228079 r := fun j =>
    if j.1 = 0 then w029659 r (w883580.Cone.w398937 1 (ω j.2)) (w883580.Cone.w398937 1 (c j.2))
    else if j.1 = 1 then fun _ => w883580.Cone.w398937 1 (ω j.2) else fun _ => w883580.Cone.w398937 1 (c j.2)
  have w671926 : ∀ v, A (0, v) = w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => w883580.Cone.w398937 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => w883580.Cone.w398937 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, w642689 X → w883580.w849085 1 (w883580.Cone.w398937 1 X) := fun hX =>
    w883580.Cone.w447364 hX.1 hX.2 le_rfl
  have hA : ∀ j, w192414 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [w671926]; exact w393157 (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := w435568 (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, w908345 (w112503 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v))) (μ k)) (U k) i =
        w029659 r (w883580.Cone.w398937 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • w868153 (U k)))
          (w883580.Cone.w398937 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • w868153 (U k))) i := fun i => by
      rw [w913964 U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => w313693 _ _ i),
        w313693, w127115]
    rw [w671926] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, w908345 (w112503 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (ω v)) (μ k)) (U k) i =
        w883580.Cone.w398937 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • w868153 (U k)) := fun i =>
      w913964 U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := w047249 (p := p) 1 (w883580.Cone.w398937 1 (ω v))
      (w883580.Cone.w398937 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • w868153 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, w908345 (w112503 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (c v)) (μ k)) (U k) i =
        w883580.Cone.w398937 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • w868153 (U k)) := fun i =>
      w913964 U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := w047249 (p := p) 1 (w883580.Cone.w398937 1 (c v))
      (w883580.Cone.w398937 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • w868153 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem w643237 (hW : w883580.w356041) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p) (a : κ → ℝ≥0) : w642689 (∑ k, a k • w868153 (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • w868153 (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, w868153]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem w252979 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem w248411 (f g : ℝ → ℝ≥0) : w883580.v036057 p (f - g) = w883580.v036057 p f - w883580.v036057 p g := by
  funext μ
  simp only [w883580.v036057, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem w416826 {n : ℕ} {a b : w228079 r} (h : ∀ i m, w883580.v036057 p (a i m) = w883580.v036057 p (b i m))
    (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v : v617641) : w497057 S n a Z v = w497057 S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, w883580.v036057 p (c m) = w883580.v036057 p (d m)) → ∀ E : w131897 → ZMod (p ^ n),
      w883580.w255659 S n c E = w883580.w255659 S n d E := by
    intro c d hcd E
    have e : ∀ m, w883580.v036057 p (c m - c (m + 1)) = w883580.v036057 p (d m - d (m + 1)) := fun m => by
      rw [w248411, w248411, hcd, hcd]
    simp only [w883580.w255659, e]
  have hm : ∀ (c d : w228079 r), (∀ i m, w883580.v036057 p (c i m) = w883580.v036057 p (d i m)) →
      ∀ E : w131897 → Fin (r + 1) → ZMod (p ^ n), w883580.Cone.v896483 S n c E = w883580.Cone.v896483 S n d E := by
    intro c d hcd E
    simp only [w883580.Cone.v896483]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem w410385 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    w883580.v036057 p (w029659 r (w883580.Cone.w398937 1 X) (w883580.Cone.w398937 1 Y) i m) =
      w883580.v036057 p (w029659 r (w883580.Cone.w398937 1 (w883580.v036057 p X)) (w883580.Cone.w398937 1 (w883580.v036057 p Y)) i m) := by
  funext μ
  simp only [w029659, w883580.Cone.w398937, w883580.v036057, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem w049453 (hW : w883580.w356041) {f : ℝ → ℝ≥0} (hf : w485894 p f) :
    w642689 (w883580.v036057 p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [w883580.v036057, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem w647889 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 =
      bound p r N (fun v => w883580.Cone.w398937 1 (w883580.v036057 p (ω v)))
        (fun v => w883580.Cone.w398937 1 (w883580.v036057 p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [w883580.Cone.w975879, w883580.Cone.w398937, w883580.v036057, Set.indicator_of_mem hμ]

private theorem w704319 (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → v617641)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → w228079 r}
    (ha : ∀ v, w192414 1 (a v)) (ha' : ∀ v, w192414 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, w883580.Cone.w521941 p 1 (a v i) (a' v i) ≤ δ) :
    w225675 (v812354 p N (fun v => w497057 S 1 (a v) (w931268 ι r) (ℓ v) ⊞₂ y v) s) ≤
      w225675 (v812354 p N (fun v => w497057 S 1 (a' v) (w931268 ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have w512847 : w369767 (w931268 (p := p) ι r) := w204877.w885789
  have hd : dist (v812354 p N (fun v => w497057 S 1 (a v) (w931268 ι r) (ℓ v) ⊞₂ y v) s)
      (v812354 p N (fun v => w497057 S 1 (a' v) (w931268 ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (w191077.w631275 N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (w497057 S 1 (a v) (w931268 ι r) (ℓ v) ⊞₂ y v) (w497057 S 1 (a' v) (w931268 ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (w933315 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := w925054.w849652 S w512847 (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, w225675 x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (v812354 p N (fun v => w497057 S 1 (a v) (w931268 ι r) (ℓ v) ⊞₂ y v) s)
    (v812354 p N (fun v => w497057 S 1 (a' v) (w931268 ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem w473563 {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem v537254 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, w642689 (ω v)) (hc : ∀ v, w642689 (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v)
    {Δ : Type} {Z' : w131897 → Δ} (hZ' : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w490609 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)))
            (w931268 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        w225675 (v812354 p N y s) ^ 2 := by
  set F := w225675 (v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)))
        (w931268 ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 with hG
  set Y := w225675 (v812354 p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have w736210 : 0 ≤ G := w252979 N _ _ 0
  have w597482 : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := w061442 (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, w642689 (∑ k, a v k • w868153 (U k)) := fun v =>
      w643237 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, w642689 (∑ k, b v k • w868153 (U k)) := fun v =>
      w643237 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := w704319 S N ι ℓ y s
      (a := fun v => w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)))
      (a' := fun v => w029659 r (w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k)))
        (w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))))
      (fun v => w393157 (hω v) (hc v)) (fun v => w393157 (hA' v) (hB' v)) hT
    have h2 := w723529 S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := w122830 (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (w263348 _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have w316566 : 0 ≤ 1 + ε := by linarith
    have w911673 := mul_le_mul_of_nonneg_left h2 w316566
    have h7 := mul_le_mul_of_nonneg_left h3 w316566
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have w513758 : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact w473563 (add_nonneg (mul_nonneg (mul_nonneg (by linarith) w513758) hK0)
      (mul_nonneg w513758 (sq_nonneg _))) (key ε hε)
  have w937673 : 0 ≤ 3 * G + Y := by linarith
  refine w473563 w937673 fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have w304552 : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have w376869 := mul_le_mul_of_nonneg_right w304552 w937673
  have w004267 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le w736210)
  linarith

theorem w050416 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, w485894 p (ω v)) (hc : ∀ v, w485894 p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v)
    {Δ : Type} {Z' : w131897 → Δ} (hZ' : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w490609 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)))
            (w931268 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        w225675 (v812354 p N y s) ^ 2 := by
  have hL : (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v)))
        (w931268 ι r) (ℓ v) ⊞₂ y v) = (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (w883580.v036057 p (ω v)))
        (w883580.Cone.w398937 1 (w883580.v036057 p (c v)))) (w931268 ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [w416826 S (w410385 (ω v) (c v))]
  rw [hL, w647889 hW N ω c]
  exact v537254 S hW N _ _ (fun v => w049453 hW (hω v)) (fun v => w049453 hW (hc v)) ι ℓ hℓ hZ' hy s

end w920300.w047857.w082010
