module

public import P.M82282
import P.M69696
import P.M11041
import P.M07773
import P.M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

theorem w516112 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ')
    (hc : w496816 y y') (φ : S.A.M.Sub Unit → ℝ) :
    w904492.w327685 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', w885143.w628945 h h' hc φ⟩

theorem v208099.w307603 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, w501155, -⟩ := h.1.range
  obtain ⟨ρ', w980239, -⟩ := h'.1.range
  refine w364654 (((w668408.w809363 h.1).1.add (w668408.w809363 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [w885143.w417725 S.d (h.1.fin i) (h'.1.fin i) (w501155 i) (w980239 i) hi, add_div]

private theorem v208099.w866923 (h : S.v208099 y x.1) (a : ℕ) : ∃ w, S.v208099 w (S.v311397 a x).1 ∧
    (∀ i, w904492.w327685 (w i) (2 * a * S.lam i)) ∧ ∀ i, w885143.w840016 (w i) (y i) := by
  obtain ⟨ρ, w501155, -⟩ := h.1.range
  obtain ⟨v, w573381, le, close, -⟩ := v208099.v311397 h a
  choose w fin hD w305471 int steps using fun i => w885143.w866923 S.d (h.1.fin i) (w501155 i) (a * S.lam i)
  have w318804 : ∀ i, w904492.w327685 (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (w829237.w448551 w573381 fin w318804 ?_ (w352097.w815415 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, w318804, steps⟩
  · simpa only [Nat.cast_mul] using (w352097.w503979 S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).v311397 (a * S.lam i)).w219048, close i, w305471 i]
  · filter_upwards [(w668408.w809363 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), w352097.w627796 S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem w952331 {w : ℕ → S.A.M.F} (h : S.v208099 y x.1) (hw : S.v208099 w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, w904492.w327685 (y i) (ρ i)) (w318804 : ∀ i, w904492.w327685 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.w731718 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.w469344 x z)) := by
  have ok : (P₀ R).v364617 R := w641762.1
  have lim := (S.w894015 ok).w731718 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, w318804 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.v492260] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem w325383 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.w469344 (S.v311397 a x ⊞ S.v311397 a x') (S.v311397 a z) =
      S.w469344 (S.v311397 a x) (S.v311397 a z) + S.w469344 (S.v311397 a x') (S.v311397 a z) := by
  obtain ⟨v, w573381, int, steps⟩ := h.w866923 a
  obtain ⟨v', hv', w318804, steps'⟩ := h'.w866923 a
  obtain ⟨w, hw, w995217, -⟩ := (S.w851747 z).w866923 a
  have w755921 : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have w012600 := w952331 (x := S.v311397 a x ⊞ S.v311397 a x') (w573381.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (w318804 i)) w995217 (fun i => le_of_eq (by ring)) w755921
  refine tendsto_nhds_unique w012600 (((w952331 w573381 hw int w995217 w755921 w755921).add
    (w952331 hv' hw w318804 w995217 w755921 w755921)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [w885143.w820902 S.d (int i) (w318804 i) ((steps i).w957266 (steps' i) hi), add_div]

theorem v208099.w162561 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) (z : S.X) : S.w469344 (x ⊞ x') z = S.w469344 x z + S.w469344 x' z := by
  have w727006 := S.w727006 (w641762 (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.v311397 a x) atTop (𝓝 x) := fun x =>
    (S.w477780 x).comp tendsto_natCast_atTop_atTop
  have point := (w727006.w547610.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.v311397 a x ⊞ S.v311397 a x') atTop (𝓝 (x ⊞ x')) :=
    (w593988.w327532.tendsto (x, x')).comp (f := fun a : ℕ => (S.v311397 a x, S.v311397 a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (w727006.w645075 box point)
    (((w727006.w645075 (clip x) point).add (w727006.w645075 (clip x') point)).congr fun a =>
      (w325383 h h' hc z a).symm)

private theorem w701411 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem w470778 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.w681733.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem w193074.w119779 (h : S.w193074 T) (h' : S.w193074 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.v759745 T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine w329950 R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', w470778 (S := S)] with i hi hi' one
  have sup := S.d.v281426 (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (w701411 _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem w193074.w377772 (h : S.w193074 T) (h' : S.w193074 T') : 0 ≤ S.v759745 T T' :=
  ge_of_tendsto (h.w119779 h') ((w470778 (S := S)).mono fun _ one =>
    div_nonneg (w701411 _ _) (by linarith))

private theorem w193074.w150591 (h : S.w193074 T) (h' : S.w193074 T') :
    Tendsto (fun i => S.d.w354763 (S.w934158 T i) (S.w934158 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.v201174 (T ⊔ T') + S.v201174 (T ⊓ T') - S.v201174 T - S.v201174 T' - S.v759745 T T')) := by
  refine ((((((h.v479243 h').w239244.add (h.v467638 h').w239244).sub h.w239244).sub h'.w239244).sub
    (h.w119779 h'))).congr' ?_
  filter_upwards [S.w582702] with i one
  rw [w934158, w934158, w885143.w929780 S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem w316507 (le : T' ≤ T) (i : ℕ) : w496816 (S.w934158 T i) (S.w934158 T' i) :=
  ((w885143.w508920 _ _).v933416 _).w957266 ((w885143.w508920 _ _).v933416 _) (w885143.w838355 (le i))

theorem w193074.w758450 (h : S.w193074 T) (h' : S.w193074 T') (z : S.X) :
    S.w760293 z T + S.w760293 z T' + S.v759745 T T' ≤ S.w760293 z (T ⊔ T') + S.w760293 z (T ⊓ T') := by
  have col := w734442 (c := 1) w641762.1 rfl (S.v319415.ν (P₀ R) z) h.w616572 h'.w616572
    (fun i => (one_mul (S.lam i)).symm ▸ w240256 T i) (fun i => (one_mul (S.lam i)).symm ▸ w240256 T' i)
    (.of_forall fun _ => le_rfl) (h.w150591 h')
  rw [w641762.2, one_mul, h.w782059 h'] at col
  have chain := (h.v479243 h').w616572.w162561 (h.v467638 h').w616572 (.of_forall (w316507 inf_le_sup)) z
  change S.w469344 _ z + S.w469344 _ z - S.w469344 _ z ≤ _ at col
  simp only [w760293]
  linarith

theorem v563462 (S : v232698 R) : S.v319415.w816080 := by
  intro u u' ξ w005195 x z hu hu' e
  have size : R.v115716 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact w641762.2
  have w464261 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (v921748.inf u).v364617 R → (𝔡 : ℝ) = (v921748.inf u).depth R →
      (v921748.inf u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.inf u)).ν (ξ • z)) =
        S.w992900 (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu w208005 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (w208005 ▸ hu.2.2 u rfl)).ne'
    rw [S.w786942 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) w641762.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← w208005, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (v921748.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 w208005
  lift (v921748.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with w936448 w535594
  rw [w208005, w535594]
  refine (w464261 ξ 𝔡 hu w208005).trans (Eq.trans ?_ (w464261 w005195 w936448 hu' w535594).symm)
  rw [show ξ * 𝔡 = w005195 * w936448 by exact_mod_cast e]

end v232698
end w357961.w075803
