module
public import P.M44762
public import P.M57676
public import P.M29024

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

theorem w005909 (ha : w849085 n a) : w762319 (w255659 S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.w152097 hE).2 _ (w673802 S ha)).1⟩
  rw [w364825, w364825, w093033]
  exact w660159 fun m hm => (S.w907751 (w041343 ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem w616143 (ha : w849085 n a) : Cone (S.w083519 n E) (w255659 S n a E) := by
  exact w673802 S ha

theorem w890105 (ha : w849085 n a) (hb : w849085 n b) (hE : w369767 E) :
    w255659 S n (a + b) E = w255659 S n a E ⊞₂ w255659 S n b E := by
  have hK := (S.w152097 hE).1
  rw [w364825, w364825, w364825, ← hK.w761187 (fun m hm => w906188 S ha (Finset.mem_range.1 hm))
    (fun m hm => w906188 S hb (Finset.mem_range.1 hm))]
  refine w660159 fun m hm => ?_
  rw [w213686 ha hb m]
  exact S.w726535 (w041343 ha m) (w041343 hb m) (Finset.mem_range.1 hm) hE

theorem w524991 (ha : w849085 n a) (t : ℝ≥0) (hE : w369767 E) : w255659 S n (t • a) E = t • w255659 S n a E := by
  rw [w364825, w364825, w024786]
  refine w660159 fun m hm => ?_
  rw [w211894 t m]
  exact S.w501587 (w041343 ha m) t (Finset.mem_range.1 hm) hE

theorem w549911 (hE : w369767 E) : w255659 S n 0 E = 0 := by
  rw [w364825]
  refine w728385 fun m hm => ?_
  have : w750049 (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [w750049, w883580.v036057]
  rw [this]
  exact w526209 S _ (Finset.mem_range.1 hm) hE

theorem w789026 (ha : w849085 n a) (hb : w849085 n b) (hE : w369767 E) :
    w530770 (w255659 S n a E) (w255659 S n b E) = v376252 p n a b := by
  have hK := (S.w152097 hE).1
  have eL : w530770 (w255659 S n a E) (w255659 S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * w025060 p (w750049 b p m') (w750049 a p m)) := by
    rw [show w255659 S n b E = w381257 (Finset.range n) (fun m => S.G (w750049 b p m) n (m + 1) E) from rfl,
      hK.w667358 (w673802 S ha) (fun m hm => w906188 S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [w044525, w364825, hK.w667358 (w906188 S hb (Finset.mem_range.1 hm'))
      (fun m hm => w906188 S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (w041343 hb m') (w041343 ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [w025060, v376252]
  rw [← integral_finset_sum _ (fun i _ => v817523 (w039053 ha i).1 (w039053 hb i).1)]
  have w790517 : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((w750049 b p m' μ : ℝ) * w750049 a p m μ) ∂w099946 p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((w750049 b p m' μ : ℝ) * w750049 a p m μ)) ∂w099946 p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [w790517]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (v817523 (w041343 hb m').1 (w041343 ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (v817523 (w041343 hb m').1 (w041343 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w774555 ha, w774555 hb]
  have h := w652374 (fun i => (w883580.v036057 p (b i) μ : ℝ)) (fun i => (w883580.v036057 p (a i) μ : ℝ)) n
  simp only [w343229 ha, w343229 hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem w589569 (ha : w849085 n a) (hb : w849085 n b) (hE : w369767 E) :
    dist (w255659 S n a E) (w255659 S n b E) ^ 2 = w521941 p n a b := by
  rw [v758105, ← w206583, ← w206583, w789026 S ha ha hE, w789026 S hb hb hE, w789026 S ha hb hE]
  simp only [v376252, w521941]
  rw [Finset.sum_congr rfl fun i _ => w978063 (w039053 ha i).1 (w039053 hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem w611898 (ha : w849085 n a) (hE : w369767 E) : w530770 (w851296 W E) (w255659 S n a E) = v296260 p n a := by
  have hK := (S.w152097 hE).1
  have hF : w851296 W E ∈ w751685 S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [w364825, hK.w667358 hF (fun m hm => w906188 S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.w308441 (w041343 ha m) (Finset.mem_range.1 hm) hE]
  simp only [w254600, v296260]
  rw [← integral_finset_sum _ (fun i _ => w698045 (w039053 ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (w698045 (w041343 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w774555 ha]
  have h := w990707 (fun i => (w883580.v036057 p (a i) μ : ℝ)) n
  simp only [w343229 ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem w186632 {Δ : Type} {Z : w131897 → Δ} (ha : w849085 n a) (hE : w369767 E) (w512847 : Indep E Z) :
    w530770 (w851296 W (v908891 E Z)) (w255659 S n a E) = v296260 p n a := by
  have hx := (S.w152097 hE).2 _ (w673802 S ha)
  have hF : Cone (S.w083519 n E) (w851296 W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.w152097 hE).2 _ (Cone.box (w673802 S ha) hF)
  have h := (w986775 w512847 hx.1 (w386961 hE.1) hxF.1 hx.2 (w866599 hE.1) ((w140289 Z).1.zero)
    (w866599 w512847.2.1)).2.1
  rw [w360789, w468558, add_zero, ← (w878789 w512847).1] at h
  rw [w044525, h, w044525, w611898 S ha hE]

theorem w865065 (ha : w849085 n a) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    w255659 S n a (fun ω => β * E ω) = w255659 S n a E := by
  rw [w364825, w364825]
  exact w660159 fun m hm => S.w200134 (j := m + 1) (w041343 ha m) (Finset.mem_range.1 hm) β hE

theorem w175288 (ha : w849085 n a) (hE : w369767 E) : w255659 S n a (fun ω => -E ω) = w255659 S n a E := by
  have h := w865065 S ha (-1) hE
  simpa using h

theorem w761562 {j : ℕ} (ha : w849085 j a) (hj : j ≤ n) (hE : w369767 E) :
    v050344 (v040221 p j ∘ E) (w255659 S n a E) ∧ w255659 S n a E = w255659 S j a (v040221 p j ∘ E) := by
  have w745764 : w369767 (v040221 p j ∘ E) := w551233.w185481 hj hE
  have e : w255659 S n a E = w255659 S j a (v040221 p j ∘ E) := by
    rw [w364825, w368836.w060105 (S.w152097 hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, w041343 ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine w660159 fun m hm => ?_
      rw [← S.w122130 (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : w750049 a p m = 0 := by
        funext μ
        simp [w750049, w883580.v036057, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact w526209 S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.w152097 w745764).2 _ (w673802 S ha)).2

theorem w147298 {γ : ℝ → ℝ≥0} {j : ℕ} (w418518 : Measurable γ) (w341837 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : w369767 E) :
    w255659 S n (w398937 j γ) E = S.G (w883580.v036057 p γ) n j E := by
  have hst := w447364 (n := n) w418518 w341837 hj
  obtain ⟨B, hB⟩ := w341837
  have hpf : w727035 p (w883580.v036057 p γ) := w136054 w418518 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.w006941 hpf hE, w364825]
    refine w728385 fun m hm => ?_
    have : w750049 (w398937 0 γ) p m = 0 := by funext μ; simp [w750049, w883580.v036057, w398937]
    rw [this]
    exact w526209 S _ (Finset.mem_range.1 hm) hE
  · rw [w364825, (S.w152097 hE).1.w191323 (Finset.mem_range.2 hj) (w906188 S hst hj)]
    · rw [w917591, if_pos rfl]
    · intro m hm w062960
      rw [w917591, if_neg w062960]
      exact w526209 S _ (Finset.mem_range.1 hm) hE

theorem w032073 (ha : w849085 n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : w369767 E) :
    w255659 S n a E = D.w173384 (w883580.v036057 p (a 0)) (w117678 p 0 ∘ E) := by
  have w745764 : w369767 (v040221 p 1 ∘ E) := w551233.w185481 hn hE
  have hpf := w039053 (p := p) ha 0
  have hd : ∀ m, w750049 a p m = if m = 0 then w883580.v036057 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [w750049, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [w750049, w883580.v036057, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [w364825, (S.w152097 hE).1.w191323 (Finset.mem_range.2 hn) (w906188 S ha hn)]
  · rw [hd, if_pos rfl]
    have w752278 := S.w305471 (w883580.v036057 p (a 0)) 1 (v040221 p 1 ∘ E) hpf w745764
    have hX : w532075 W 1 (v040221 p 1 ∘ E) = 0 := by
      simp only [w532075, Finset.range_one, w068635]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show v040221 p 0 ∘ (v040221 p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact w246748 _
    rw [hX, w259134] at w752278
    change S.Z (w883580.v036057 p (a 0)) 1 (v040221 p 1 ∘ E) = _
    rw [w752278]
    simp only [w901719, Finset.range_one, w068635]
    congr 1
    funext ω
    simp only [Function.comp, w117678, v040221, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact w526209 S _ (Finset.mem_range.1 hm) hE

theorem w206136 (hW : w356041) {j : ℕ} (hj : j ≤ n) (hE : w369767 E) :
    w255659 S n (w398937 j 1) E = w851296 W (v040221 p j ∘ E) := by
  rw [w147298 S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have w745764 : w369767 (v040221 p j ∘ E) := w551233.w185481 hj hE
  rw [show w883580.v036057 p 1 = w157580 p from rfl, ← S.w122130 le_rfl hj]
  change S.G (w157580 p) j j (v040221 p j ∘ E) = w851296 W (v040221 p j ∘ E)
  have hpf := w925589 (p := p)
  have w527694 : w025060 p (w157580 p) (w157580 p) = w254600 p (w157580 p) := by
    simp only [w025060, w254600]
    congr 1
    funext μ
    simp only [w157580, Set.indicator]
    split_ifs <;> simp
  have w463900 : w254600 p (w157580 p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂w099946 p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 w478601.w388431
    have h2 := w478601.v839673 (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂w099946 p, (w157580 p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have w590971 : μ ∈ v383305 p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [w157580, Set.indicator_of_mem w590971]
    simp only [w254600]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.w288990 (by have := S.w868376; omega)]
    exact D.w550038.2.2
  have hd : dist (S.G (w157580 p) j j (v040221 p j ∘ E)) (w851296 W (v040221 p j ∘ E)) ^ 2 = 0 := by
    rw [v758105, ← w206583,
      show w530770 (S.G (w157580 p) j j (v040221 p j ∘ E)) (S.G (w157580 p) j j (v040221 p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl w745764,
      w044525 (S.G (w157580 p) j j (v040221 p j ∘ E)) (w851296 W (v040221 p j ∘ E)), S.w308441 hpf le_rfl w745764,
      w761826 w745764.1, w745764.H, ZMod.card, Nat.cast_pow, Real.log_pow, w527694, w463900, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem w086207 (ha : w849085 n a) (hE : w369767 E) {u : W.M.F} (hu : w406324 u) : 0 ≤ w530770 (w255659 S n a E) u := by
  rw [w044525]
  refine le_trans ?_ (w667358 u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [w044525]
  have hj := Finset.mem_range.1 hm
  exact w398690 (S.w907751 (w041343 ha m) hj) (S.w515524 (w041343 ha m) (w041343 ha m) le_rfl le_rfl hj) hE hu

end w883580.Cone
