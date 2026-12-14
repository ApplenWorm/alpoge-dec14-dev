module
public import P.M14364
public import P.M75123
public import P.M77788
public import P.M11705
public import P.M40159
public import P.M66579
public import P.M40318

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w539281
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230
open w439130.v875870.w066109 (w361804 w197799 w679122 w369102 w096859)

theorem w505721 {k : Type} [Field k] {V : w667230 k} {D : V.v211053} {U : V.X.affineOpens}
    {f : V.K} (hf : D.w660656 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.v843634) : w784698 x f := by
  have hu : w784698 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.w707000 x)] at h

theorem w277154 (hL : w110534) {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.v294081 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, w784698 P.pt (f i))
    (c : w877358 F → Fin (q + 1)) : (fun w : w877358 F ↦ -Real.log (w.norm (P.v080867 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.w603097).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem v983619 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : v875870.w128115)
    (w472908 : w064737) (w319278 : w463130) (w013289 : w604267.w128115) {G₀ : ℕ → ℕ}
    (w381350 : w096485 G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : w604267.w253412 e err)
    (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.w487496) (hA : A.w898903)
    (hYW : ∀ i, w959603 (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (w988597 w053395 : V.w793149) (w369714 w271016 : Fin p → V.w793149), K.w722998 w988597 → A.w722998 w053395 →
        (∀ i, w722998 (Y i) (w369714 i)) → (∀ i, w722998 (W i) (w271016 i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (w877358 F)) (j : T → Fin p),
              w988597.v319926 P + (∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w271016 (j w) F P w - w.1.w370835)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * w053395.v319926 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := w886819 k V A hA
  let w812885 : Bool → V.v211053 := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, w713276, heq⟩ := w552858 k V Bool w812885
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := w096859 w990074 w241891 w819823 K hK 𝒜.τ 𝒜.independent
  choose sz w240261 using (w241891 k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose w096610 hI hI0 w284390 using fun o ↦ w352749 w319278 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := w690460 w096610
  obtain ⟨g₁, hg₁⟩ := w690460 fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := w690460 fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := w690460 fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := w690460 fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨w715606, w698821⟩ := w690460 fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, w140021⟩ := w690460 fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + w715606 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have w277716 : 𝒜.v074912 g := ⟨by omega, fun i j ↦ w968506 (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (w240261 _)⟩
  have w398641 : w854558 g 𝒜.τ φ := w968506 (by omega) (w240261 φ)
  have w596599 : ∀ b i, w854558 g 𝒜.τ (f b i) := fun b i ↦ w968506 (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (w240261 _)
  have w619246 : ∀ l, w854558 g 𝒜.τ (σ l) := fun l ↦ w968506 (by have := hg₃ l; omega) (w240261 _)
  have w575453 : m ≤ g := by omega
  have w311964 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have w907650 : ∀ o a, w085055 (I o) (𝒜.U a) (H o a) := fun o a ↦
    w284390 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, w854558 g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact w968506 (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (w240261 _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact w568469 _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := w698821 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast w140021 i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, w641926, w907864⟩ := w361804 w472908 𝒜 w713276 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) w812885
  have w214098 : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (w319278 k V (Y i)).1 (hYW i).1
    · exact (w319278 k V (W i)).1 (hYW i).2.1
  let w278423 : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, w512847, w776354⟩ := (w472908 k V).2.2 _ w278423 (by rintro (_ | o); exacts [w641926, w214098 o])
  refine ⟨Z, w512847, fun w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194 ↦ ?_⟩
  let N : ℕ+ := v038148 (G₀ g)
  obtain ⟨w555082, w076243⟩ := w066109.w716970 hL w577424 𝒜 K w988597 (f false) w194647 (hf false) N
  obtain ⟨w697783, w631487⟩ := w066109.w716970 hL w577424 𝒜 A w053395 (f true) w403622 (hf true) N
  let w523171 : Fin p ⊕ Fin p → V.w793149 := Sum.elim w369714 w271016
  have w446975 : ∀ o, w722998 (I o) (w523171 o) := by
    rintro (i | i)
    exacts [w108215 i, w993194 i]
  choose w685884 w280082 using fun o ↦ w716970 hL w013289 𝒜 (I o) (w523171 o) (H o) (w446975 o) (w907650 o) N
  obtain ⟨N'', w862039⟩ := w197799 hL w133031 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let w645653 : ℕ+ := w555082 * w697783 * ∏ o, w685884 o
  let NT : ℕ+ := w645653 ^ (M₀ + 1)
  have w041014 : w555082 ∣ w645653 := dvd_mul_of_dvd_left (dvd_mul_right w555082 w697783) _
  have w143579 : w697783 ∣ w645653 := dvd_mul_of_dvd_left (dvd_mul_left w697783 w555082) _
  have w084702 : ∀ o, w685884 o ∣ w645653 := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have w958299 : w645653 ∣ NT := dvd_pow_self w645653 (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P w144009 hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (w278423 o : Set V.X) := fun o h ↦ w144009 (w776354 o h)
  obtain ⟨w264725, hunit, hsupp, w015007⟩ := w907864 F P (hoff none)
  have w710677 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have w714902 := (w381350 g k V q s 𝒜 w277716 F P w264725).resolve_left
    (w015007 _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ w369102 𝒜 P ⟨0, w264725 0⟩ w
  have w721131 : ∀ (w : w877358 F) l, w.norm (P.v080867 (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ w714902 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ w277716 hφ w398641
    (fun i ↦ ⟨hf false i, w596599 false i⟩) hσ w575453 w619246 (fun i ↦ ⟨hf true i, w596599 true i⟩) F P w264725).resolve_left
    (w015007 _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), w907650 (.inl (j w)) (b w), w907650 (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨w864910, w180663⟩ : ∃ u : w877358 F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * w369714 (j ⟨w, h⟩) F P w - w271016 (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * w369714 (j ⟨w, h⟩) F P w - w271016 (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨w298886, w860469⟩ : ∃ u : w877358 F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.v080867 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.v080867 (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.v080867 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.v080867 (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have w881833 : ∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w271016 (j w) F P w - w.1.w370835) =
      ∑ w ∈ T, (w864910 w - w.w370835) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [w180663 w w.2]
  have w506912 : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.v080867 (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.v080867 (H (.inr (j w)) (b w) i))) - w.1.w370835) =
      ∑ w ∈ T, (w298886 w - w.w370835) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [w860469 w w.2]
  have w524585 : ∀ w : w877358 F, 0 ≤ Real.log (w.bound w645653) := fun w ↦ Real.log_nonneg ((hL F).2.1 w w645653 1).1
  have w690640 : ∀ w : w877358 F, ((M₀ : ℝ) + 1) * Real.log (w.bound w645653) = Real.log (w.bound NT) := fun w ↦ by
    rw [w956827 hL w w645653 (M₀ + 1)]
    push_cast
    ring
  have w594884 : ∀ w : w877358 F, |w988597 F P w - -Real.log (w.norm (P.v080867 (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((w076243 F P w (b w) (hb w).1 (hsupp false) (w721131 w)).trans (w550838 hL w w041014)).trans
        (w550838 hL w w958299)
  have w914168 : ∀ w : w877358 F, |w053395 F P w - -Real.log (w.norm (P.v080867 (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((w631487 F P w (b w) (hb w).1 (hsupp true) (w721131 w)).trans (w550838 hL w w143579)).trans
        (w550838 hL w w958299)
  have w826361 : ∀ w ∈ T, w864910 w ≤ w298886 w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [w180663 w hw, w860469 w hw, ← w690640 w]
    set i := j ⟨w, hw⟩
    have hY : |w369714 i F P w + Real.log (⨆ l, w.norm (P.v080867 (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (w685884 (.inl i))) :=
      w280082 (.inl i) F P w (b w) (hb w).1 (w710677 (.inl i)) (w721131 w)
    have hW : |w271016 i F P w + Real.log (⨆ l, w.norm (P.v080867 (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (w685884 (.inr i))) :=
      w280082 (.inr i) F P w (b w) (hb w).1 (w710677 (.inr i)) (w721131 w)
    have hY' := (le_abs_self _).trans (hY.trans (w550838 hL w (w084702 (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (w550838 hL w (w084702 (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have w797787 := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound w645653) ≤ M₀ * Real.log (w.bound w645653) :=
      mul_le_mul_of_nonneg_right (hcM i) (w524585 w)
    nlinarith
  have hfK := w277154 hL P (f false)
    (fun i ↦ w505721 (hf false i) (w264725 i) (hsupp false)) b
  have w800715 := w862039 F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) w721131
  have hest := w679122 hL NT N'' (fun w ↦ w988597 F P w) (fun w ↦ w053395 F P w)
    (fun w ↦ -Real.log (w.norm (P.v080867 (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.v080867 (f true (b w))))) w864910 w298886 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 w311964 hfK w800715.1 w594884 w914168 w826361
    (by rw [← w506912]; exact hineq) w800715.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have w795580 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [w881833]
  unfold w793149.v319926
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [w795580] at hest
  linarith [hest]

end w439130.v875870.w604267.w539281
