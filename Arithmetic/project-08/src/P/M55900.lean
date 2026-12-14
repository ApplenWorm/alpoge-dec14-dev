module

public import P.M01845
import P.M00243

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.w023195
open w142571

variable {ρ κ ρ' κ' : Type}

def w954330 (k : ℕ) (s : w911996 v642603 ρ κ) : w911996 w656522 ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem w615808 [DecidableEq ρ] {s : w911996 v642603 ρ κ} (h : s.v225906 w142571.v887503) (k : ℕ) :
    (w954330 k s).v225906 w142571.v887503 :=
  ⟨fun i => w284078 (h.1 i) k, h.2⟩

theorem w776215 (k : ℕ) (s : w911996 v642603 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 v642603 ρ' κ') :
    w954330 k (s.v108763 u s') = (w954330 k s).v108763 u (w954330 k s') := by
  simp only [w911996.v108763, w954330, w911996.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : w915910 w656522}
  {f : w473935 w656522} {f' : w473935 v642603}

theorem w710751 (hf : v354363 w142571.v887503 (w445076 m.F) f) {v : Matrix ρ κ ℤ} (w573381 : w803745 v)
    {x x' : κ → w142571 w656522} (hx : ∀ i, (x i).v887503) (hx' : ∀ i, (x' i).v887503) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have w755921 : ∀ {x x' : κ → w142571 w656522}, (∀ i, (x i).v887503) → (∀ i, (x' i).v887503) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.v796781 w348829 m.w218559 ⟨v, _, β⟩ _ ⟨hx, w573381⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.w762187 w348829 m.w218559 (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨w755921 hx hx', by simpa only [dist_comm] using w755921 hx' hx⟩

structure w095890 (f : w473935 w656522) (f' : w473935 v642603) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ), s.v225906 w142571.v887503 →
    Tendsto (fun k => f (w954330 k s)) atTop (𝓝 (f' s))

def w018879 (f : w473935 w656522) : w473935 v642603 := fun s => limUnder atTop fun k => f (w954330 k s)

theorem w440816 (hf : v354363 w142571.v887503 (w445076 m.F) f) : w095890 f (w018879 f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => w710751 hf hs.2 (w615808 hs p.1).1 (w615808 hs p.2).1 s.β) ?_))
    simpa [w954330] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.w470586 (hs.1 i))

theorem w444071 (m : w915910 w656522) : w095890 (w445076 m.F) (w445076 (w406245 m)) where
  tendsto s hs := by
    simp only [w694990]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => w292165 m.mass hs.2 _ _ s.β) ?_)
    simpa [w954330] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (w292587 m (hs.1 i))

namespace w095890
variable (lim : w095890 f f')
include lim

theorem eq {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v887503) (hs' : s'.v225906 w142571.v887503)
    (h : ∀ k, f (w954330 k s) = f (w954330 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v887503) (hs' : s'.v225906 w142571.v887503)
    (h : ∀ k, f (w954330 k s) ≤ f (w954330 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : v354363 w142571.v887503 (w445076 m.F) f) (s : w911996 v642603 ρ κ) (g : Equiv.Perm (v257026 v642603))
    (hs : s.v225906 w142571.v887503) (hg : w663204 g) : f' (s.w809305 (w142571.move g)) = f' s := by
  obtain ⟨h, w876644, approx⟩ := w038724 m hs.1 hg
  have valid : (s.w809305 (w142571.move g)).v225906 w142571.v887503 := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => w710751 hf hs.2 (w615808 valid k).1
      (fun i => w348829.move (w284078 (hs.1 i) k) (w876644 k)) s.β) ?_)).congr
    fun k => hf.w727006.move _ (h k) (w615808 hs k) (w876644 k)) (lim.tendsto s hs)
  simpa [w954330, w911996.w809305] using tendsto_finsetSum Finset.univ fun i _ =>
    (w292587 m (approx i).chain).dist (approx i).tendsto

theorem w727006 (hf : v354363 w142571.v887503 (w445076 m.F) f) : v602443 w142571.v887503 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.v078602 hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [w911996.v078602, w776215]
    exact hf.w727006.add _ _ (w615808 hs k) (w615808 hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (w911996.w120854 hx β)).congr fun k =>
    hf.w727006.diag _ β fun j => w284078 (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' w573381 hq := lim.le hs' hs fun k =>
    hf.w727006.mono _ _ p p' q (w615808 hs k) (w615808 hs' k) e e' w573381 fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  w881442 s u s' hs hs' hb := lim.le (hs.v078602 hs') hb fun k => by
    have valid := w615808 hb k
    rw [w776215] at valid
    rw [w911996.v078602, w776215, w776215]
    exact hf.w727006.w881442 _ u _ (w615808 hs k) (w615808 hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' w937026 hd :=
    lim.eq ⟨fun i => w348829.add (hs.1 i) hx' (on i) w937026 hd, hs.2⟩ hs fun k => by
      simpa only [w954330, w911996.w809305, w264352] using hf.w727006.context _ _ _ _ (w615808 hs k)
        (fun i => (w820327 k (hs.1 i) (on i)).2) (w284078 hx' k) (w820327 k hx' w937026).2 (w305849 k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.w232864 fun i => s.β i + c) hs).congr fun k => hf.w727006.raise _ c (w615808 hs k))
    ((lim.tendsto s hs).add_const _)
end w095890

theorem w712619 (m : w915910 w656522) : w988133 w142571.v887503 (w445076 (w406245 m)) fun ℓ => w018879 (m.Δ ℓ) :=
  have lim := w444071 m
  have w099867 : ∀ ℓ : ℕ, ℓ.Prime → w095890 (m.Δ ℓ) (w018879 (m.Δ ℓ)) :=
    fun _ hℓ => w440816 (m.w218559.w025881 hℓ)
  { w727006 := fun ℓ hℓ => (w099867 ℓ hℓ).w727006 (m.w218559.w025881 hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (w099867 ℓ hℓ).eq hs' hs fun k =>
      m.w071617.prime ℓ hℓ _ i (w615808 hs k) (w615808 hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((w099867 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.w071617.le ℓ hℓ _ (w615808 hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, w758493, w353121⟩ := w641732 atTop s.v s.β
        (fun k β => w445076 m.F (w954330 k (s.w232864 β))) (fun β => w445076 (w406245 m) (s.w232864 β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (w445076 m.F (w954330 k s) - m.Δ ℓ (w954330 k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (w445076 (w406245 m) s - w018879 (m.Δ ℓ) s)) (fun β => lim.tendsto (s.w232864 β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((w099867 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.w071617.star _ (w615808 hs k) P hP)
      exact ⟨sh, w, share, w758493, w353121.trans (le_add_of_nonneg_right hε.le)⟩ }

end w357961.w023195
