module

public import P.M64137

@[expose] public section

open Filter Topology Set
noncomputable section
namespace w357961.w792033

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def w778835 (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem w695471 : IsCompact (w778835 ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem w226348 (h : w492976 v sh w) : w ∈ w778835 ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem w145854 (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => w082968 v w := by
  unfold w082968
  fun_prop

theorem w488861 {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, w492976 v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    w492976 v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k w573381 => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k w573381)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem w233922 {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (w513829 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ w492976 v sh w ∧
      d i ≤ w082968 v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ w492976 v sh w ∧ d' ≤ w082968 v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := w695471.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => w226348 hi.2.1)
  obtain ⟨w758493, share⟩ := w488861 (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, w758493, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((w513829 β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((w513829 β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have w353121 := (((w145854 v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at w353121
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) w353121 (hu.mono fun i hi => hi.2.2)

end w357961.w792033
