import P.M45104
import P.M86866
import P.M61981

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116 w371391)
open w742786 (shift w486150)

variable {g n k d : ℕ}

private theorem w753652 (w309973 : w020006) {M : v296206 ℂ g n} (hM : M.v225906) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : w490443 k d n}
    (hu : w996808 M a a' u) (w573381 : w996808 M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := w309973 g n k d Unit ⊤ M.w658876 (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 w573381]

private theorem w143239 (w309973 : w020006) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (w713276 : O.Nonempty) {G : Finset ℕ} {M : ℂ → v296206 ℂ g n}
    (hM : ∀ s ∈ O, (M s).v225906 ∧ (M s).w658876 = G) (hc : ∀ q, ContinuousOn (fun s => (M s).v493246 q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → w490443 k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      w996808 (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := w713276
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → v296206 ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := w309973 g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem w789813 (w309973 : w020006) {M : v296206 ℂ g n} (hM : M.v225906) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → w490443 k d n}
    (w573381 : ∀ l, w996808 M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).w767388) :
    {l | ¬(v l).w767388}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := w309973 g n k d ℂ P.range M.w658876 (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (w573381 l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have w190203 : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot w190203).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem w975825 (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    v080867 p ((1 - l) • y + l • y') = (1 - l) * v080867 p y + l * v080867 p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [v080867, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem w290466 (C : w569116 ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem w965179 {M : v296206 ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : w490443 k d n} (w573381 : w996808 M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : w996808 M b b' v₀)
    (h₁ : w996808 M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [w573381.2 i, h₀.2 i, h₁.2 i, h', w290466, w290466, w975825, w975825]
  simp

private theorem w786732 {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → w490443 k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (w573381 : ContinuousAt v x) : ContinuousAt (fun x => w490443.v563462 (κ x) (v x)) x :=
  (w742786.w266398 hκ w573381.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 w573381.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 w573381.snd i).snd))

private theorem w948267 (cl : w742786.w325526) (tr : v652689) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : v296206 ℂ g n} (hM : M.v225906) (hM' : M'.v225906) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.v463352 M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : w490443 k d n}
    (hu : w996808 M' (w742786.w943695 Φ μ k (shift M.tow569116 k a))
      (w742786.w943695 Φ μ (k + 1) (shift M.tow569116 (k + 1) a')) u) :
    w996808 M a a' (u.v563462 ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, w584886⟩ := cl.w083346 hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.w083346 hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', w607904⟩ := w742786.w128875 cl hM'.1 h.1 w584886
  obtain ⟨f', hf', w160708⟩ := w742786.w128875 cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (w742786.w943695 Φ μ k (shift M.tow569116 k a))
    (w742786.w943695 Φ μ (k + 1) (shift M.tow569116 (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val w607904
    simp only [w742786.w752135, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val w160708
    simp only [w742786.w752135, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem w935149 : w161555 := by
  intro E w309973 tr ce g n k d N e M M' a a' y hg w533919 hd hM hb w926604 hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.w357698
  have w733344 := E.w340082
  have nm := E.w173104
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have w104093 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).v463352 (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have w741945 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).w355524 := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have w328037 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' w328037.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(w742786.w867960.v032252 cl w733344 nm w328037.1.1 hk hg' w328037.2.1.1).1 w328037.2.2.1.1.1,
        fun i j hij => w328037.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [w328037.2.1.2 i, w328037.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have w917482 : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (w926604 i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (w926604 i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have w500537 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).w355524 ∧ Function.Injective fun i => w i s := by
    filter_upwards [w000881] with s hs
    exact ⟨w741945 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, w362383⟩ := ce g n k d M' r z w hg hr w533919 hd hdiff hC' hb w917482 w500537
  obtain ⟨v, w573381⟩ := w143239 w309973 hk hg' hd hO w000881.exists (M := M') (G := (M' 0).w658876)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (w742786.w485436 (C := fun s => (M (s ^ N)).tow569116) hΦ (w104093 e) a)
    (w742786.w485436 (C := fun s => (M (s ^ N)).tow569116) hΦ (w104093 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).v563462 (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [w000881, w362383] with s hs hcs
  obtain ⟨w303175, w926297, w557112⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have w328037 := hy (s ^ N)
  have w951823 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have w013595 := fun l => (w573381 s hs l).2
  have h₀ := w013595 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := w013595 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := w753652 w309973 w951823 hk hg' hd h₁ w303175
  have w152520 : (v (s, 0)).v563462 (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine w753652 w309973 w328037.1 hk hg' hd (w948267 cl tr hk hg' w328037.1 w951823 hIs ?_) w328037.2.1
    rw [hμ]
    exact h₀
  have w890153 : ∀ l, (((v (s, l)).v563462 (s ^ (-e))).v645707 ↔ (v (s, l)).v645707) ∧
      (((v (s, l)).v563462 (s ^ (-e))).w767388 ↔ (v (s, l)).w767388) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : w490443 k d n => x.2 i) w152520
    simp only [w490443.v563462] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have w618899 : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact w965179 l (w013595 l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra w713276
    apply w557112 i j w713276
    rw [w618899 l i, w618899 l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have w347513 : (v (s, 0)).w767388 := (w890153 0).2.1 (w152520 ▸ w328037.2.2.1)
  refine ⟨fun l => ⟨w786732 (κ := fun p => p.1 ^ (-e))
      (((w104093 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (w573381 s hs l).1,
    (w890153 l).1.2 ⟨(w742786.w867960.v032252 cl w733344 nm w951823.1 hk hg' (w013595 l).1).2 (w741945 s hs).1, hinj l⟩⟩,
    ?_, w152520, by rw [← hv1], w926297⟩
  exact (w789813 w309973 w951823 hk hg' hd (v := fun l => v (s, l)) w013595 w347513).subset fun l hl h =>
    hl ((w890153 l).2.2 h)

end w439130.w705092.w494574.w570755
