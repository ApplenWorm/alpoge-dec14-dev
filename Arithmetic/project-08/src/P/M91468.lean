module

public import P.M78254

@[expose] public section

namespace w387988

open Filter Topology

variable {L : PeriodPair}

private theorem w700647 {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have w910414 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have w567686 : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (w910414 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * w567686
  subst hg₃ hg₂ w567686
  ring

private def w014165 (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem w014165.v480196 {t : ℂ} (ht : w014165 L t) : w014165 L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem w014165.v121055 {s t : ℂ} (hs : w014165 L s) (ht : w014165 L t)
    (hst : w014165 L (s + t)) : w014165 L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem w492808 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem w849730 (hD : w397761) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem w151667 (hD : w397761) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : w014165 L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def w029958 (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem w869684 (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem w726504 (a b : ℂ) :
    Meromorphic (w029958 L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (w869684 a x)).mul
    (w869684 b x)).mul (w869684 (a + b) x)

private theorem w941309 (a b z : ℂ) :
    meromorphicOrderAt (w029958 L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := w869684 (L := L) a z
  have hB := w869684 (L := L) b z
  have hC := w869684 (L := L) (a + b) z
  rw [show w029958 L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem w208968 (hD : w397761) {a b : ℂ}
    (ha : w014165 L a) (hb : w014165 L b) (hab : w014165 L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (w029958 L a b) z := by
  have hba : w014165 L (b - a) := hb.v121055 ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [w941309]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, w151667 hD h0 ha rfl, w151667 hD h0 hb rfl,
      w151667 hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, w151667 hD h1 ha.v480196 (by ring : z = z + a + -a),
      w151667 hD h1 hba (by ring : z + b = z + a + (b - a)),
      w151667 hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, w151667 hD h2 hb.v480196 (by ring : z = z + b + -b),
      w151667 hD h2 hba.v480196 (by ring : z + a = z + b + -(b - a)),
      w151667 hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, w151667 hD h3 hab.v480196 (by ring : z = z + (a + b) + -(a + b)),
      w151667 hD h3 hb.v480196 (by ring : z + a = z + (a + b) + -b),
      w151667 hD h3 ha.v480196 (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (w849730 hD h0) (w849730 hD h1))
    (w849730 hD h2)) (w849730 hD h3)

private theorem w363226 (hH : w823782) {t : ℂ} (ht : w014165 L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem w716509 (hF : w513139) {s t : ℂ} (hs : w014165 L s)
    (ht : w014165 L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem w387081 (hH : w823782) (hP : w231072)
    {t : ℂ} (ht : w014165 L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem w785540 (hF : w513139) (hH : w823782)
    (hP : w231072) (w512847 : w228062) {a b : ℂ} (ha : w014165 L a)
    (hb : w014165 L b) (hab : w014165 L (a + b)) :
    Tendsto (w029958 L a b) (𝓝[≠] 0) (𝓝 (w027482 L)) := by
  have hΔ := w700647 (w363226 hH ha)
    (w363226 hH hb) (w363226 hH hab)
    (w716509 hF ha hb (by simpa using (hb.v121055 ha (by rwa [add_comm])).v480196.1))
    (w716509 hF ha hab (by simpa using hb.v480196.1))
    (w716509 hF hb hab (by simpa using ha.v480196.1))
  have h := ((((w512847 L).2.mul (w387081 hH hP ha)).mul
    (w387081 hH hP hb)).mul (w387081 hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [w029958]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem w918650 : w194878 := by
  intro hF hH hP w512847 w980278 hD L a b w158765 hb2 ha hb hab z hz
  have hA : w014165 L a := ⟨ha, w158765⟩
  have hB : w014165 L b := ⟨hb, hb2⟩
  have hAB : w014165 L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem w158765 hb2⟩
  obtain ⟨c, hc⟩ := w980278 L (w029958 L a b) (fun _ ↦ 1)
    (w726504 a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [w029958, add_right_comm w l, w492808 hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        w208968 hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (w029958 L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have w333658 : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (w029958 L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z w333658).continuousAt.mul (hcont a w158765)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : w029958 L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have w130285 : c = w027482 L :=
    tendsto_nhds_unique (hc' 0) (w785540 hF hH hP w512847 hA hB hAB)
  exact hcz.trans w130285

end w387988
