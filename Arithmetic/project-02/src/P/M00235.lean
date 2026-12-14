import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w385610

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S}

theorem w114336 (hM : w690427 b M) (β : S.w931005) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.tow398337.w978195 h1.2.1]
  intro h0
  rw [h0, w877358.v511322] at h2
  exact zero_ne_one h2

theorem w854379 (hM : w690427 b M) (β : S.w931005) : M.par β ≠ 0 := by
  intro h0
  have h := w114336 hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem w573174 (hM : w690427 b M) {β : S.w931005} {c : Ω}
    (hc : M.par β * M.par (S.w224517 β) = algebraMap Ω F c) :
    M.v (S.w224517 β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.w224517 β)) = b c := by
  have e1 := congrArg (M.v (S.w224517 β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.tow398337.ext, w114336 hM (S.w224517 β), mul_one] at e1
  rw [map_mul, hM.tow398337.ext, w114336 hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem w005946 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x = w553964 y) : x = y :=
  le_antisymm ((w240364 hy hx).mp h.ge) ((w240364 hx hy).mp h.le)

theorem v272779 (hM : w690427 b M) (s : S.ι → Ω) (k : S.w931005 → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.v259673, w553964 (b (s (S.w224517 β).1)) - w553964 (b (s β.1)) = k β * M.v725453 β)
    {β : S.w931005} (hβ : β ∈ S.v259673) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.w224517 β) = algebraMap Ω F c) :
    k (S.w224517 β) = -k β ∧ b (s (S.w224517 β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := w573174 hM hc
  have w055743 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have w239942 : M.v725453 β = w553964 (b c) := by unfold w289150.v725453; rw [e1]
  have w667311 : M.v725453 (S.w224517 β) = w553964 (b c) := by unfold w289150.v725453; rw [S.w460929, e2]
  have hpos : 0 < w553964 (b c) := (w607921 w055743).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.w224517 β) (S.w093545.mpr hβ)
  rw [S.w460929, w667311] at h2
  rw [w239942] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.w224517 β) + k β : ℤ) : ℝ) * w553964 (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.w224517 β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.w224517 β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.w224517 β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine w005946 hj (mul_ne_zero hi (zpow_ne_zero _ w055743)) ?_
    rw [w309752 hi (zpow_ne_zero _ w055743), w129929]
    linarith

theorem w296950 (Kv : M.tow815563.w032377 b) (β : S.w931005) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.v276258 Ω β (a ^ n) = n * M.v276258 Ω β a := by
  have h1 : M.v276258 Ω β 1 = 0 := by simpa using Kv.w461952 β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.v276258 Ω β (a ^ m) = m * M.v276258 Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.w681958 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.w681958 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section w941028

variable {s : S.ι → Ω} {k : S.w931005 → ℤ} {G : S.w931005 → F}

theorem w580589 (hM : w690427 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (β : S.w931005) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (w854379 hM β)
  · exact one_ne_zero

theorem w504910 (hM : w690427 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (β : S.w931005) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.tow398337.w098248]
  split_ifs
  · rw [map_zpow₀, w114336 hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem w333972 [w030724 Ω F] (hC : w325526) (hM : w690427 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) {x : w877358 Ω F}
    {β : S.w931005} (hx : M.Over x β) : x.v121985 (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.w224517 β)).1.1 x (M.w506214.mpr hx)
    rw [x.w428718 (w854379 hM β)] at g1
    rw [x.w428718 (w854379 hM (S.w224517 β))] at g2
    have e := congrArg x.v121985 hc
    rw [hC.w633397 Ω F x _ _ (w854379 hM _) (w854379 hM _), hC.w041664 Ω F x c hc0] at e
    rw [x.w674486 hC.w633397 (w854379 hM β)]
    have h0 : x.v121985 (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.v976526 hC.w633397

theorem w258524 [w030724 Ω F] (hC : w325526) (hM : w690427 b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.v259673, w553964 (b (s (S.w224517 β).1)) - w553964 (b (s β.1)) = k β * M.v725453 β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (β : S.w931005) :
    G (S.w224517 β) / G β ∈ M.v129527 β := by
  by_cases hβ : β ∈ S.v259673
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨w770581, hbs⟩ := v272779 hM s k hs hk hβ hc0 hc1 hc
    have hp := w854379 hM β
    have hq : M.par (S.w224517 β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.w224517 β) / G β = algebraMap Ω F (s (S.w224517 β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.w224517 β), hG β, ite_eq_left (S.w093545.mpr hβ), ite_eq_left hβ, w770581, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.w766522 hC hM.tow398337 β (le_of_eq ?_)
    have w055743 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ w055743), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.w104225.mp hβ
    rw [ho, div_self (w580589 hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.w766522 hC hM.tow398337 β (by rw [map_one])

theorem w247900 (hM : w690427 b M) (Kv : M.tow815563.w032377 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (β : S.w931005) :
    M.v276258 Ω β (G β) = if β ∈ S.v259673 then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.w681958 β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (w854379 hM β)),
      Kv.w461952 β _ (hs _), zero_add, w296950 Kv β (w854379 hM β)]
    have h1 : M.v276258 Ω β (M.par β) = 1 := by
      rw [Kv.w697669 β (M.par β) 1 (by rw [one_smul]; exact w114336 hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.w461952 β _ (hs _)]

theorem w501258 (hM : w690427 b M) (Kv : M.tow815563.w032377 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (i : S.ι) :
    w246623 M G i = -∑ β ∈ S.v259673 with β.1 = i, k β := by
  set T := S.v259673.filter (fun β : S.w931005 => β.1 = i) with hT
  have hf : ∀ P, -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.w931005) ∈ S.v259673 then k ⟨i, P⟩ else 0) := fun P => by
    rw [w247900 hM Kv hs hG]
  have hsub : Function.support (fun P => -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => w877358 L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => w877358 L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have w573381 : ∀ P, w203214 M G i P = -(if (⟨i, P⟩ : S.w931005) ∈ S.v259673 then k ⟨i, P⟩ else 0) :=
    fun P => by unfold w203214; rw [v211053.w436091 _ hfin, hf]
  have hsupp : (w203214 M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => w877358 L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, w573381, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => w877358 L (S.K j)) i)
        sigma_mk_injective.injOn,
      w203214 M G i P = (fun β : S.w931005 => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [w573381, ite_eq_left hP.1]
  unfold w246623 v211053.v957260
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.w931005 => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem w826839 (hC : w325526) (hM : w690427 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) (i : S.ι) :
    w422934 M G i = b (s i) := by
  have := hC.w807625 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => w504910 hM hG ⟨i, P⟩
  unfold w422934
  simp only [h]
  exact ciSup_const

end w941028

end w385610

theorem w385610 : w147819 := by
  intro w537204 _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := w537204.w482450
  have Kv := w537204.v508934 hB hM
  have hz : ∀ x : w877358 Ω F, -x.v121985 (G (M.sp x)) = 0 := fun x => by
    rw [w385610.w333972 hC hM hs hG (M.w827493 x), neg_zero]
  refine ⟨⟨w385610.w580589 hM hs hG, w385610.w258524 hC hM hs hk hG,
    fun i P P' => (w385610.w504910 hM hG ⟨i, P⟩).trans (w385610.w504910 hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (w385610.w333972 hC hM hs hG (M.w827493 x))⟩,
    ?_, fun i => ⟨w385610.w826839 hC hM hG i, w385610.w501258 hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : w877358 Ω F => -x.v121985 (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold w157548
  rw [v211053.w436091 _ hfin, hz]
  simp

end w439130.w893729.v084879
