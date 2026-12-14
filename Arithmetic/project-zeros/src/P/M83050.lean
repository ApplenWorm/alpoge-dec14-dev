module
public import P.M31020
public import P.M57454
public import P.M05742
public import P.M29024
public import P.M95453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877.w139609
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857.w204877

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem w950632 {c c' : w617383 p 0} (hc : w820074 c) (hc' : w820074 c')
    (h : ¬ LinearIndependent (ZMod p) ![w135277 c, w135277 c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := w201716.1 hc
  have hy := w201716.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, w713276⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => w713276 h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : w135277 c' = b • w135277 c := by
    have : t • w135277 c' = -(s • w135277 c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have w055743 : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := w510632 (p := p) (0 + 1)
  obtain ⟨w564077, w814361⟩ := hbij.2 fun _ => b
  have hd : w117678 p 0 w564077 = b := congrFun w814361 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), w117678 p 0 x = w117678 p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit w564077 := (w791363 (p := p) (n := 0) w564077).2 (by rw [hd]; exact w055743)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [w135277, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, w197875, hd]

omit [W.IsDense] in
private theorem w120686 {c c' : w617383 p 0} (h : LinearIndependent (ZMod p) ![w135277 c, w135277 c']) :
    Indep (w357546 ι c) (w357546 ι c') := by
  have hu := w606606 (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := w063112.w523873 hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (w250976.1 hu2).2.2

omit [W.IsDense] in
private theorem w035565 {f : ℝ → ℝ≥0} (hf : w727035 p f) : w025060 p f (w157580 p) = w254600 p f := by
  unfold w025060 w254600
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp [w157580, Set.indicator_of_mem hμ]
  · simp [w157580, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem w324829 {c c' : w617383 p 0} (hc : w820074 c) (hc' : w820074 c') {f f' : ℝ → ℝ≥0} (hf : w727035 p f)
    (hf' : w727035 p f') (hff : w025060 p f f' = 0) :
    w530770 (S.G f 1 1 (w357546 ι c)) (S.G f' 1 1 (w357546 ι c')) = 0 := by
  have hE : w369767 (w357546 ι c) := w308142 hc
  have w745764 : w369767 (w357546 ι c') := w308142 hc'
  by_cases hli : LinearIndependent (ZMod p) ![w135277 c, w135277 c']
  · have hi := w120686 (ι := ι) hli
    have hx := (S.w152097 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.w152097 (n := 1) w745764).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact w145035 hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := w950632 hc hc' hli
    have e : w357546 ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * w357546 ι c ω := w246463 ι _ _
    rw [e, S.w200134 hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem w468537 {c c' : w617383 p 0} (hc : w820074 c) (hc' : w820074 c') {f : ℝ → ℝ≥0} (hf : w727035 p f) :
    0 ≤ w530770 (S.G f 1 1 (w357546 ι c)) (w433116 D 1 (w357546 ι c')) := by
  have hE : w369767 (w357546 ι c) := w308142 hc
  have w745764 : w369767 (w357546 ι c') := w308142 hc'
  by_cases hli : LinearIndependent (ZMod p) ![w135277 c, w135277 c']
  · have hi := w120686 (ι := ι) hli
    have hx := (S.w152097 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.w152097 (n := 1) w745764).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (w145035 hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := w950632 hc hc' hli
    have e : w357546 ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * w357546 ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (w246463 ι (β : ZMod (p ^ (0 + 1))) c) ω
      show v489398 _ ι c ω = _ * v489398 _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.w200134 hf le_rfl _ w745764]
    have hK := (S.w152097 (n := 1) w745764).1
    have hGf : S.G f 1 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.w083519 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have w417284 : S.G (w157580 p) 1 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.w083519 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨w157580 p, 1, w925589, le_rfl, rfl⟩)
    have hR : w433116 D 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.w083519 1 (w357546 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ w417284 _ hR _ hGf
    rw [S.w214842 w745764, w044525, S.w308441 hf le_rfl w745764, S.gram f (w157580 p) 1 1 1 _ hf w925589 le_rfl le_rfl w745764,
      w035565 hf] at e2
    norm_num at e2
    linarith

private theorem w184198 (w112801 : v364617 p γ lam) (d : ℕ) :
    (w381257 (Finset.range d) fun l => S.co γ lam 1 (w357546 ι (v663444 l : w617383 p 0))) =
      S.w975828 (lam • w157580 p - γ) ι (low p 0 d) ⊞₂ lam • w381257 (Finset.range d) fun l => w433116 D 1 (w357546 ι (v663444 l : w617383 p 0)) := by
  have hγ' : w727035 p (lam • w157580 p - γ) := (w727035.smul w925589 lam).v121055 w112801.pf.1.1
  have hU : w369767 fun ω (l : Fin d) => w357546 ι (v663444 (l : ℕ) : w617383 p 0) ω := by
    have h := w536483 (ι := ι) (1 : w234091 p 0) d
    have e : (fun ω (l : Fin d) => w357546 ι (w080701.v099498 (1 : w234091 p 0) l) ω) =
        fun ω (l : Fin d) => w357546 ι (v663444 (l : ℕ) : w617383 p 0) ω := by
      funext ω l
      rw [w151609.w981806]
    rwa [e] at h
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun (l : Fin d) => w357546 ι (v663444 (l : ℕ) : w617383 p 0)) hU
  have w512847 : ∀ l ∈ Finset.range d, S.Z (lam • w157580 p - γ) 1 (w357546 ι (v663444 l : w617383 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • w157580 p - γ, 1, hγ', le_rfl, (congrFun (S.w951578 (lam • w157580 p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • w433116 D 1 (w357546 ι (v663444 l : w617383 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (w381257 (Finset.range d) fun l => S.co γ lam 1 (w357546 ι (v663444 l : w617383 p 0))) =
      w381257 (Finset.range d) fun l =>
        S.Z (lam • w157580 p - γ) 1 (w357546 ι (v663444 l : w617383 p 0)) ⊞₂ lam • w433116 D 1 (w357546 ι (v663444 l : w617383 p 0)) := rfl
  rw [e1, w900957.w761187 w512847 hR, w024786, w357961.w560388.w816222.w267166 S hγ' d]
  congr 1
  refine w660159 fun l _ => ?_
  exact (congrFun (S.w951578 (lam • w157580 p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem w124075 {l d : ℕ} (h : l < d) : (v663444 l : w617383 p 0) ∈ w357961.w560388.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem w884232 (l : ℕ) : w820074 (v663444 l : w617383 p 0) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [w135277, w117678] at h1

private def w963380 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : w617383 p 0 :=
  ∑ l : Fin (r + 1), (w846005 r (v : ZMod (p ^ (0 + 1))) α l) • (v663444 (l : ℕ) : w617383 p 0)

omit [Fact p.Prime] in
private theorem w685365 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (w963380 (p := p) r v α) (α : ℕ) = 1 := by
  unfold w963380
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [w846005]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem w913481 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : w820074 (w963380 (p := p) r v α) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [w135277, Finsupp.mapRange_apply, w685365, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [w117678] at h1

omit [Fact p.Prime] in
private theorem w301085 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    w963380 (p := p) r v α ∈ w357961.w560388.low p 0 (r + 1) := by
  unfold w963380
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w124075 l.2)

omit [Fact p.Prime] in
private theorem w316752 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => w786356 (v : ZMod (p ^ 1)) (v558972 ι r ω) α) = w357546 ι (w963380 (p := p) r v α) := by
  funext ω
  unfold w963380 w357546
  rw [w703576.w514360]
  simp [v957874, w786356, Matrix.mulVec, dotProduct, w204877.v558972]

omit [W.IsDense] in
private theorem w796871 {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 1 b) (E : w131897 → ZMod (p ^ 1)) :
    w883580.w255659 S 1 b E = S.G (w883580.v036057 p (b 0)) 1 1 E := by
  unfold w883580.w255659
  rw [Finset.range_one, w068635]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem w142718 {a : w228079 r} (ha : w192414 1 a) (w : v617641) :
    ∃ (c : Fin (r + 1) → w617383 p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, w820074 (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      w497057 S 1 a (v558972 ι r) w = w381257 Finset.univ fun α => S.G (w883580.v036057 p (a (σ α) 0)) 1 1 (w357546 ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => v663444 (α : ℕ), Fin.rev, fun α => w884232 α, fun α => w124075 α.2,
      Fin.rev_bijective, ?_⟩
    show w883580.Cone.v896483 S 1 (a ∘ Fin.rev) (v558972 ι r) = _
    unfold w883580.Cone.v896483
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [w796871 S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨w963380 r v, id, w913481 r v, w301085 r v, Function.bijective_id, ?_⟩
    show w883580.Cone.v896483 S 1 a (fun ω => w786356 (v : ZMod (p ^ 1)) (v558972 ι r ω)) = _
    unfold w883580.Cone.v896483
    congr 1
    funext α
    rw [w796871 S (ha α), w316752 v α]
    rfl

private theorem w120601 (l : ℕ) : w820074 (v663444 l : w617383 p 0) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [w135277, w117678] at h1

omit [Fact p.Prime] in
private theorem w478052 {a : w617383 p 0} {d : ℕ} (ha : a ∈ w357961.w560388.low p 0 d) :
    w357961.w560388.v642264 a 1 ≤ w357961.w560388.low p 0 d := by
  unfold w357961.w560388.v642264
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem w170611 {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, w530770 (u i) (v j) ≤ w530770 (w381257 s u) (w381257 t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, w530770 (u i) (v j) ≤ ∑ i ∈ s, w530770 (u i) (w381257 t v) :=
        Finset.sum_le_sum fun i _ => w357961.w080701.w667358 (u i) t v
    _ = ∑ i ∈ s, w530770 (w381257 t v) (u i) := Finset.sum_congr rfl fun i _ => w044525 _ _
    _ ≤ w530770 (w381257 t v) (w381257 s u) := w357961.w080701.w667358 _ s u
    _ = w530770 (w381257 s u) (w381257 t v) := w044525 _ _

omit [W.IsDense] in
private theorem w789732 {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    w025060 p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold w025060
  simp [h]

omit [W.IsDense] in
private theorem w993293 {f : ℝ → ℝ≥0} (hf : w727035 p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    w025060 p f (lam • w157580 p - w868153 U) = lam * w254600 p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • w157580 p - w868153 U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ v383305 p
      · simp [w868153, Set.indicator_of_notMem hμ, w157580, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold w025060 w254600
  simp_rw [h]
  exact integral_const_mul _ _

private theorem w467774 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : v617641) :
    0 ≤ w530770 (w497057 S 1 a (v558972 ι r) w) (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) u) := by
  have hUT : w192414 1 (v993865 r 1 (w868153 U)) := w100935 hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := w142718 S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := w142718 S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (w170611 _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine w324829 S (hc α) (hc' β) (w883580.Cone.w039053 (ha _) 0) (w883580.Cone.w039053 (hUT _) 0)
    (w789732 (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [w883580.v036057, haU _ 0 μ hμ]
  · simp [w883580.v036057, w924767 _ 0 μ hμ]

private theorem w165925
    (w112801 : v364617 p (w868153 U) lam) {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : v617641) :
    0 ≤ w530770 (w497057 S 1 a (v558972 ι r) w) (S.w379132 (w868153 U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, w005232, hσ, hz⟩ := w142718 S (ι := ι) ha w
  have hneg := w780333 S ha (w885789 (ι := ι)) w (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1)))
  have w779092 : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).v480196 W = w457746 W (w490805 (p ^ (0 + 1)) ι (r + 1)) := by
    simp [w036615.v480196, w036615.v114596]
  rw [w779092] at hneg
  set z := w497057 S 1 a (v558972 ι r) w with w080598
  have w028660 : w727035 p (lam • w157580 p - w868153 U) := w727035.v121055 (w727035.smul (w925589 (p := p)) lam) w112801.pf.1.1
  set R := w381257 (Finset.range (r + 1)) fun l => w433116 D 1 (w357546 ι (v663444 l : w617383 p 0)) with w726349
  have hR : 0 ≤ w530770 z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (w170611 _ _ _ _)
    exact w468537 S (hc α) (w120601 l) (w883580.Cone.w039053 (ha _) 0)
  set Z' := S.w975828 (lam • w157580 p - w868153 U) ι (low p 0 (r + 1)) with w548958
  have w512847 : (lam : ℝ) * w790473 p 1 a ≤ w530770 z Z' := by
    rw [hz, w044525]
    refine le_trans (le_of_eq ?_) (w357961.w080701.w667358 _ _ _)
    have e : ∀ α, w530770 Z' (S.G (w883580.v036057 p (a (σ α) 0)) 1 1 (w357546 ι (c α))) =
        (lam : ℝ) * w254600 p (w883580.v036057 p (a (σ α) 0)) := by
      intro α
      have hf : w727035 p (w883580.v036057 p (a (σ α) 0)) := w883580.Cone.w039053 (ha (σ α)) 0
      rw [w044525, ← S.w930692 hf (hc α) le_rfl, S.w977949 hf w028660 (w478052 (w005232 α)),
        w573973 (hc α) le_rfl, w993293 hf (fun μ hμ => by simp [w883580.v036057, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold w790473 w883580.Cone.v296260
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => w254600 p (w883580.v036057 p (a i 0))).symm
  have hsplit := w184198 S (ι := ι) w112801 (r + 1)
  unfold w911996.w379132
  erw [hsplit]
  have h1 := w828581 z (Z' ⊞₂ lam • R) (lam • w457746 W (w490805 (p ^ (0 + 1)) ι (r + 1)))
  have h2 := w828581 z Z' (lam • R)
  rw [w659468] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ w530770 z (w457746 W (w490805 (p ^ (0 + 1)) ι (r + 1))) + w790473 p 1 a)]

theorem w039047 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : v617641) :
    0 ≤ w530770 (w497057 S 1 a (v558972 ι r) w) (v749107 S U lam ι r u) := by
  have hT := w467774 S (ι := ι) hW hUo hUI ha haU w u
  have hV := w165925 S (ι := ι) w112801 ha haU w
  unfold v749107
  refine le_trans ?_ (w828581 _ _ _)
  rw [w659468]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end w920300.w047857.w204877.w139609
