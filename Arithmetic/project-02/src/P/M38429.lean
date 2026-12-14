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
  simp only [w911996.v108763, w911996.w809305, w911996.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem w346631 (ϱ : ℝ) (x x' : w142571 N) (ϑ : ℝ) :
    up ϱ I (w911996.v908891 x x' ϑ) = w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [w911996.v908891, w911996.w809305, apply_ite (lift ϱ I)]

theorem w251443 {s : w911996 N ρ κ} (h : s.w662836 I) (le : I ⊆ I') : s.w662836 I' := fun i => (h i).v426630 le

theorem w409692 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.w662836 I) (h' : s'.w662836 I) (u : Matrix ρ κ' ℤ) :
    (s.v108763 u s').w662836 I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem w981716 {x x' : w142571 N} (h : x.w892331 I) (h' : x'.w892331 I) (ϑ : ℝ) : (w911996.v908891 x x' ϑ).w662836 I := by
  rintro (_ | _)
  exacts [h, h']

theorem w962907 {Q : w142571 N → Prop} {x x' : w142571 N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).v225906 Q := w911996.w372783 h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'}

theorem w086469 (hs : s.v225906 v818032) : ∃ I, s.w662836 I := w181075 s.x hs.1

theorem w167858 (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) : ∃ I, s.w662836 I ∧ s'.w662836 I :=
  let ⟨I, h⟩ := w086469 hs
  let ⟨I', h'⟩ := w086469 hs'
  ⟨I ∪ I', w251443 h Finset.subset_union_left, w251443 h' Finset.subset_union_right⟩

theorem w306931 (hs : s.v225906 v818032) (on : s.w662836 I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).v225906 w142571.v887503 :=
  (eventually_all.2 fun i => (on i).w284666).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : w473935 N}

theorem w775313 (hf : v602443 w142571.v887503 f) (hs : s.v225906 v818032) (on : s.w662836 I) {x' : w142571 N} (w937026 : x'.w892331 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.w809305 fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [w306931 hs on, w937026.w284666, eventually_ge_atTop 0] with ϱ valid chain w041845
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift w041845) chain (w937026.lift w041845) hd]
  simp only [w911996.w809305, fun i => w326206 (on i) w937026 hd w041845]

theorem w340193 (hf : v602443 w142571.v887503 f) (hs : s.v225906 v818032) (on : s.w662836 I) (w937026 : s.w662836 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have w609506 : ∀ {A B : Finset N}, s.w662836 A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [w020905, Finset.union_sdiff_self_eq_union] using!
      w775313 hf hs h (w413883 (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [w609506 (B := I') on, w609506 (B := I) w937026] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure w843786 (l : Filter ℝ) (f f' : w473935 N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} {I : Finset N},
    s.v225906 v818032 → s.w662836 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def w861497 (l : Filter ℝ) (f : w473935 N) : w473935 N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.w662836) s)

variable {l : Filter ℝ}

theorem w373476 (hl : l ≤ atTop) (hf : v602443 w142571.v887503 f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} {I : Finset N},
      s.v225906 v818032 → s.w662836 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : w843786 l f (w861497 l f) where
  tendsto hs on :=
    have w611638 := Classical.epsilon_spec (w086469 hs)
    (tendsto_nhds_limUnder (conv hs w611638)).congr' (hl (w340193 hf hs w611638 on))

namespace w843786
variable [l.NeBot] (lim : w843786 l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) (on : s.w662836 I) (w937026 : s'.w662836 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' w937026)

theorem le (hs : s.v225906 v818032) (hs' : s'.v225906 v818032) (on : s.w662836 I) (w937026 : s'.w662836 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' w937026) (hl h)

theorem move (hf : v602443 w142571.v887503 f) (s : w911996 N ρ κ) (g : Equiv.Perm (v257026 N)) (hs : s.v225906 v818032)
    (hg : w663204 g) : f' (s.w809305 (w142571.move g)) = f' s := by
  obtain ⟨A, w876644⟩ := hg
  obtain ⟨B, on⟩ := w086469 hs
  replace w876644 := w876644.mono (Finset.subset_union_left (s₂ := B))
  replace on := w251443 on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, w876644⟩, hs.2⟩ hs
    (fun i => (on i).move w876644.w901088.1 w876644.w901088.2) on ((w306931 hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, w876644⟩]
  simp only [w911996.w809305, w659628 w876644]

theorem w727006 (hf : v602443 w142571.v887503 f) : v602443 v818032 f' where
  add s s' hs hs' := by
    obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.v078602 hs') (w409692 on w937026 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' w937026))
    filter_upwards [w306931 hs on, w306931 hs' w937026] with ϱ valid valid'
    rw [w911996.v078602, w239865]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := w911996.w120854 hx β
    obtain ⟨I, on⟩ := w086469 hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((w306931 hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' w573381 hq := by
    obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine lim.le hl hs' hs w937026 on ?_
    filter_upwards [w306931 hs on, w306931 hs' w937026] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' w573381 fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  w881442 s u s' hs hs' hb := by
    obtain ⟨I, on, w937026⟩ := w167858 hs hs'
    refine lim.le hl (hs.v078602 hs') hb (w409692 on w937026 0) (w409692 on w937026 u) ?_
    filter_upwards [w306931 hs on, w306931 hs' w937026, w306931 hb (w409692 on w937026 u)]
      with ϱ valid valid' block
    rw [w239865] at block
    rw [w911996.v078602, w239865, w239865]
    exact hf.w881442 _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ w937026 hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add w937026 hd⟩, hs.2⟩ hs (fun i => (on i).add w937026 hd) on
      (w775313 hf hs on w937026 hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := w086469 hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.w232864 fun i => s.β i + c) hs on).congr'
      (hl ((w306931 hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem w680292 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : w911996 N ρ κ, s.v225906 w142571.v887503 → (s.w680292 i q c).v225906 w142571.v887503 → f (s.w680292 i q c) = f s)
    (hs : s.v225906 v818032) (hs' : (s.w680292 i q c).v225906 v818032) : f' (s.w680292 i q c) = f' s :=
  let ⟨_, on⟩ := w086469 hs
  lim.eq hl hs' hs on on ((w306931 hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem w071617 {Δ Δ' : ℕ → w473935 N} (h : w988133 w142571.v887503 f Δ)
    (w099867 : ∀ ℓ : ℕ, ℓ.Prime → w843786 l (Δ ℓ) (Δ' ℓ)) : w988133 v818032 f' Δ' where
  w727006 ℓ hℓ := (w099867 ℓ hℓ).w727006 hl (h.w727006 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (w099867 ℓ hℓ).w680292 hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := w086469 hs
    le_of_tendsto_of_tendsto ((w099867 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((w306931 hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := w086469 hs
    obtain ⟨sh, w, share, w758493, w353121⟩ := w641732 l s.v s.β
      (fun ϱ β => f (up ϱ I (s.w232864 β))) (fun β => f' (s.w232864 β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.w232864 β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((w099867 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((w306931 hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, w758493, w353121.trans (le_add_of_nonneg_right hε.le)⟩
end w843786

end w357961.w993984
