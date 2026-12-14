module
public import P.M75123
public import P.M77788
public import P.M11705
public import P.M40159
public import P.M66579
public import P.M40318

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

private theorem w244170 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w686994 {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem w105052 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem w505721 {k : Type} [Field k] {V : w667230 k} {D : V.v211053} {U : V.X.affineOpens}
    {f : V.K} (hf : D.w660656 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.v843634) : w784698 x f := by
  have hu : w784698 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.w707000 x)] at h

private theorem w277154 (hL : w110534) {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.v294081 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, w784698 P.pt (f i))
    (c : w877358 F → Fin (q + 1)) : (fun w : w877358 F => -Real.log (w.norm (P.v080867 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.w603097).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem v983619 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : w128115)
    (w472908 : w064737) {G₀ : ℕ → ℕ} (w381350 : w096485 G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : w253412 e err) (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ)
    (D : Fin p → V.v211053) (hK : K.w487496) (hA : A.w898903) (hD : ∀ i, (D i).w417471) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (w988597 w053395 : V.w793149) (w627752 : Fin p → V.w793149), K.w722998 w988597 → A.w722998 w053395 →
        (∀ i, (D i).w722998 (w627752 i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.v294081 F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (w877358 F)) (j : T → Fin p),
            w988597.v319926 P + (∑ w : T, (w627752 (j w) F P w - w.1.w370835)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * w053395.v319926 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := w886819 k V A hA
  let w812885 : Option (Option (Fin p)) → V.v211053 := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, w713276, heq⟩ := w552858 k V (Option (Option (Fin p))) w812885
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := w096859 w990074 w241891 w819823 K hK 𝒜.τ 𝒜.independent
  choose sz w240261 using (w241891 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := w686994
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have w277716 : 𝒜.v074912 g := ⟨by omega, fun i j => w244170 (hgb (.inl (i, j))) (w240261 _)⟩
  have w398641 : w854558 g 𝒜.τ φ := w244170 (by omega) (w240261 φ)
  have w596599 : ∀ o i, w854558 g 𝒜.τ (f o i) := fun o i => w244170 (hgb (.inr (.inl (o, i)))) (w240261 _)
  have w619246 : ∀ l, w854558 g 𝒜.τ (σ l) := fun l => w244170 (hgb (.inr (.inr l))) (w240261 _)
  have w575453 : m ≤ g := by omega
  have w311964 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, w512847, w323015⟩ := w361804 w472908 𝒜 w713276 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) w812885
  refine ⟨Z, w512847, fun w988597 w053395 w627752 w194647 w403622 w970660 => ?_⟩
  let N : ℕ+ := v038148 (G₀ g)
  obtain ⟨w555082, w076243⟩ := w716970 hL w577424 𝒜 K w988597 (f none) w194647 (hf none) N
  obtain ⟨w697783, w631487⟩ := w716970 hL w577424 𝒜 A w053395 (f (some none)) w403622 (hf (some none)) N
  choose w278384 w393929 using fun i => w716970 hL w577424 𝒜 (D i) (w627752 i) (f (some (some i))) (w970660 i)
    (hf (some (some i))) N
  obtain ⟨N'', w862039⟩ := w197799 hL w133031 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let w645653 : ℕ+ := w555082 * w697783 * ∏ i, w278384 i
  have w041014 : w555082 ∣ w645653 := dvd_mul_of_dvd_left (dvd_mul_right w555082 w697783) _
  have w143579 : w697783 ∣ w645653 := dvd_mul_of_dvd_left (dvd_mul_left w697783 w555082) _
  have w811978 : ∀ i, w278384 i ∣ w645653 := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (w645653 : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P w144009 hE T j => ?_⟩
  obtain ⟨w264725, hunit, hsupp, w015007⟩ := w323015 F P w144009
  have w714902 := (w381350 g k V q s 𝒜 w277716 F P w264725).resolve_left
    (w015007 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => w369102 𝒜 P ⟨0, w264725 0⟩ w
  have w721131 : ∀ (w : w877358 F) j, w.norm (P.v080867 (𝒜.t (c w) j)) ≤ w.bound N := fun w => w714902 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ w277716 hφ w398641
    (fun i => ⟨hf none i, w596599 none i⟩) hσ w575453 w619246 (fun i => ⟨hf (some none) i, w596599 (some none) i⟩) F P w264725).resolve_left
    (w015007 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), w596599 _ _⟩)
  obtain ⟨w864910, w180663⟩ : ∃ u : w877358 F → ℝ, ∀ w (h : w ∈ T), u w = w627752 (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then w627752 (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨w298886, w860469⟩ : ∃ u : w877358 F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.v080867 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.v080867 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have w881833 : ∑ w : T, (w627752 (j w) F P w - w.1.w370835) = ∑ w ∈ T, (w864910 w - w.w370835) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [w180663 w w.2]
  have w506912 : ∑ w : T, (-Real.log (w.1.norm (P.v080867 (f (some (some (j w))) (c w)))) - w.1.w370835) =
      ∑ w ∈ T, (w298886 w - w.w370835) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [w860469 w w.2]
  have w594884 : ∀ w : w877358 F, |w988597 F P w - -Real.log (w.norm (P.v080867 (f none (c w))))| ≤ Real.log (w.bound w645653) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (w076243 F P w (c w) (hc w).1 (hsupp none) (w721131 w)).trans (w105052 hL w w041014)
  have w914168 : ∀ w : w877358 F, |w053395 F P w - -Real.log (w.norm (P.v080867 (f (some none) (c w))))| ≤
      Real.log (w.bound w645653) := fun w => by
    rw [sub_neg_eq_add]
    exact (w631487 F P w (c w) (hc w).1 (hsupp (some none)) (w721131 w)).trans (w105052 hL w w143579)
  have w826361 : ∀ w ∈ T, w864910 w ≤ w298886 w + Real.log (w.bound w645653) := fun w hw => by
    rw [w180663 w hw, w860469 w hw]
    have h₁ := (le_abs_self _).trans
      (w393929 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (w721131 w))
    have h₂ := w105052 hL w (w811978 (j ⟨w, hw⟩))
    linarith
  have hfK := w277154 hL P (f none)
    (fun i => w505721 (hf none i) (w264725 i) (hsupp none)) c
  have w800715 := w862039 F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) w721131
  have hest := w679122 hL w645653 N'' (fun w => w988597 F P w) (fun w => w053395 F P w)
    (fun w => -Real.log (w.norm (P.v080867 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.v080867 (f (some none) (c w))))) w864910 w298886 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 w311964 hfK w800715.1 w594884 w914168 w826361
    (by rw [← w506912]; exact hineq) w800715.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have w795580 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [w881833] at ⊢
  unfold w793149.v319926
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [w795580] at hest
  linarith [hest]

end w439130.v875870.w066109
