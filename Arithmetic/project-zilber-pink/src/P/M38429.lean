module

public import P.M64361
import P.M00243

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w993984
open w142571
set_option linter.unusedSectionVars false

variable {N : Type} [w855532 N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : w911996 N ρ κ) : w911996 N ρ κ := s.w809305 (lift ϱ I)

theorem w239865 (ϱ : ℝ) (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') :
    up ϱ I (s.v108763 u s') = (up ϱ I s).v108763 u (up ϱ I s') := by
  exact congrArg (w911996.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem w346631 (ϱ : ℝ) (x x' : w142571 N) (ϑ : ℝ) :
    up ϱ I (w911996.v908891 x x' ϑ) = w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (w911996.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem w251443 {s : w911996 N ρ κ} (h : s.w662836 I) (le : I ⊆ I') : s.w662836 I' :=
  fun i => (h i).v426630 le
theorem w409692 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.w662836 I) (h' : s'.w662836 I)
    (u : Matrix ρ κ' ℤ) :
    (s.v108763 u s').w662836 I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem w981716 {x x' : w142571 N} (h : x.w892331 I) (h' : x'.w892331 I) (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).w662836 I := by
  rintro (_ | _)
  exacts [h, h']
theorem w962907 {Q : w142571 N → Prop} {x x' : w142571 N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).v225906 Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'}

theorem w086469 (hs : s.v225906 v818032) : ∃ I, s.w662836 I :=
  w142571.w181075 s.x hs.1
theorem w167858 (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) : ∃ I, s.w662836 I ∧ s'.w662836 I := by
  obtain ⟨I, h⟩ := w086469 hs
  obtain ⟨J, h'⟩ := w086469 hs'
  exact ⟨I ∪ J, w251443 h Finset.subset_union_left, w251443 h' Finset.subset_union_right⟩
theorem w306931 (hs : s.v225906 v818032) (on : s.w662836 I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).v225906 w142571.v887503 :=
  (Filter.eventually_all.2 fun i => (on i).w284666).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : w473935 N}

theorem w775313 (hf : v602443 w142571.v887503 f) (hs : s.v225906 v818032) (on : s.w662836 I)
    {x' : w142571 N} (w937026 : x'.w892331 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.w809305 fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [w306931 hs on, w937026.w284666, eventually_ge_atTop 0]
    with ϱ w573381 hc w041845
  exact (congrArg (fun x => f (w911996.mk s.v x s.β)) (funext fun i => w326206 (on i) w937026 hd w041845)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') w573381 (fun i => (on i).lift w041845) hc (w937026.lift w041845) hd)

private theorem w606608 (hf : v602443 w142571.v887503 f) (hs : s.v225906 v818032) (on : s.w662836 I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := w775313 hf hs on (w413883 (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [w911996.w809305, w020905] using h
theorem w340193 (hf : v602443 w142571.v887503 f) (hs : s.v225906 v818032) (on : s.w662836 I)
    (w937026 : s.w662836 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [w606608 hf hs on I', w606608 hf hs w937026 I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure w843786 (l : Filter ℝ) (f f' : w473935 N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} {I : Finset N},
    s.v225906 v818032 → s.w662836 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def w861497 (l : Filter ℝ) (f : w473935 N) : w473935 N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.w662836) s)

variable {l : Filter ℝ}

theorem w373476 (hl : l ≤ atTop) (hf : v602443 w142571.v887503 f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} {I : Finset N},
      s.v225906 v818032 → s.w662836 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    w843786 l f (w861497 l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold w861497
  rw [ha.limUnder_eq]
  exact ha.congr' ((w340193 hf hs hε on).filter_mono hl)
namespace w843786
variable [l.NeBot] (lim : w843786 l f f') (hl : l ≤ atTop)
include lim hl

private theorem w113573 (hs : s.v225906 v818032) (on : s.w662836 I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) (on : s.w662836 I) (w937026 : s'.w662836 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.w113573 hl hs on (lim.tendsto hs' w937026) h
theorem le (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) (on : s.w662836 I) (w937026 : s'.w662836 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' w937026) (h.filter_mono hl)
theorem move (hf : v602443 w142571.v887503 f) (s : w911996 N ρ κ) (g : Equiv.Perm (v257026 N))
    (hs : s.v225906 v818032)
    (hg : w663204 g) : f' (s.w809305 (w142571.move g)) = f' s := by
  obtain ⟨J, w513829⟩ := hg
  obtain ⟨I, hI⟩ := w086469 hs
  have hK : Renaming g (I ∪ J) := w513829.mono Finset.subset_union_right
  have on : s.w662836 (I ∪ J) := w251443 hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, w513829⟩, hs.2⟩ hs
    (fun i => (on i).move hK.w901088.1 hK.w901088.2) on ?_
  filter_upwards [w306931 hs on] with ϱ w573381
  exact (congrArg (fun x => f (w911996.mk s.v x s.β))
    (funext fun i => (w659628 hK ϱ (s.x i)).symm)).trans
    (hf.move _ g w573381 ⟨_, hK⟩)
theorem w727006 (hf : v602443 w142571.v887503 f) : v602443 v818032 f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' w573381 hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ w937026 hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine lim.w113573 hl (hs.v078602 hs') (w409692 on w937026 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' w937026)) ?_
    filter_upwards [w306931 hs on, w306931 hs' w937026] with ϱ w573381 hv'
    rw [w911996.v078602, w239865]
    exact hf.add _ _ w573381 hv'
  · have hs := w911996.w120854 hx β
    obtain ⟨I, on⟩ := w086469 hs
    refine lim.w113573 hl hs on tendsto_const_nhds ?_
    filter_upwards [w306931 hs on] with ϱ w573381
    exact hf.diag (fun j => (x j).lift ϱ I) β w573381.1
  · obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine lim.le hl hs' hs w937026 on ?_
    filter_upwards [w306931 hs on, w306931 hs' w937026] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' w573381 fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine lim.le hl (hs.v078602 hs') hb (w409692 on w937026 0) (w409692 on w937026 u) ?_
    filter_upwards [w306931 hs on, w306931 hs' w937026,
      w306931 hb (w409692 on w937026 u)] with ϱ h₁ h₂ h₃
    simp only [w911996.v078602, w239865] at *
    exact hf.w881442 _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add w937026 hd⟩, hs.2⟩ hs (fun i => (on i).add w937026 hd) on
      (w775313 hf hs on w937026 hd)
  · obtain ⟨I, on⟩ := w086469 hs
    refine lim.w113573 hl (s := s.w232864 fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [w306931 hs on] with ϱ w573381
    exact hf.raise _ c w573381
theorem w680292 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : w911996 N ρ κ, s.v225906 w142571.v887503 → (s.w680292 i q c).v225906 w142571.v887503 →
      f (s.w680292 i q c) = f s)
    (hs : s.v225906 v818032) (hs' : (s.w680292 i q c).v225906 v818032) : f' (s.w680292 i q c) = f' s := by
  obtain ⟨I, on⟩ := w086469 hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [w306931 hs on, w306931 hs' on] with ϱ w573381 hv'
  exact hf _ w573381 hv'
theorem w071617 {Δ Δ' : ℕ → w473935 N} (h : w988133 w142571.v887503 f Δ)
    (w099867 : ∀ ℓ : ℕ, ℓ.Prime → w843786 l (Δ ℓ) (Δ' ℓ)) : w988133 v818032 f' Δ' := by
  refine ⟨fun ℓ hℓ => (w099867 ℓ hℓ).w727006 hl (h.w727006 ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (w099867 ℓ hℓ).w680292 hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := w086469 hs
    refine le_of_tendsto_of_tendsto ((w099867 ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((w306931 hs on).mono fun ϱ w573381 => h.le ℓ hℓ _ w573381).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := w086469 hs
  obtain ⟨sh, w800729⟩ := (((w306931 hs on).filter_mono hl).mono fun ϱ w573381 =>
    h.star _ w573381 P hP ε hε).choice
  obtain ⟨w, hw⟩ := w800729.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => w082968 s.v w := by
    unfold w082968
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i w573381 =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i w573381), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((w099867 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.w232864 β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end w843786

end w357961.w993984
