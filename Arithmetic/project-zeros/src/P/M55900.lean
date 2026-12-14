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
    (w954330 k s).v225906 w142571.v887503 := And.intro (fun i => w284078 (h.1 i) k) h.2

theorem w776215 (k : ℕ) (s : w911996 v642603 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 v642603 ρ' κ') :
    w954330 k (s.v108763 u s') = (w954330 k s).v108763 u (w954330 k s') := by
  simp only [w954330, w911996.v108763, w911996.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem w549876 (k : ℕ) (s : w911996 v642603 ρ κ) (s' : w911996 v642603 ρ' κ') :
    w954330 k (s.v078602 s') = (w954330 k s).v078602 (w954330 k s') := w776215 k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : w915910 w656522}
  {f : w473935 w656522} {f' : w473935 v642603}

theorem w710751 (hf : v354363 w142571.v887503 (w445076 m.F) f) {v : Matrix ρ κ ℤ} (w573381 : w803745 v)
    {x x' : κ → w142571 w656522} (hx : ∀ i, (x i).v887503) (hx' : ∀ i, (x' i).v887503) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → w142571 w656522, (∀ i, (y i).v887503) → (∀ i, (y' i).v887503) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (v354363.v796781 w348829 m.w218559 hf ⟨v, y, β⟩ y' (And.intro hy w573381) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.w762187 w348829 m.w218559 (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure w095890 (f : w473935 w656522) (f' : w473935 v642603) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ), s.v225906 w142571.v887503 →
    Tendsto (fun k => f (w954330 k s)) atTop (𝓝 (f' s))

def w018879 (f : w473935 w656522) : w473935 v642603 := fun s => limUnder atTop fun k => f (w954330 k s)

theorem w440816 (hf : v354363 w142571.v887503 (w445076 m.F) f) : w095890 f (w018879 f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (w954330 k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact w710751 hf hs.2 (fun i => w284078 (hs.1 i) p.1) (fun i => w284078 (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((w292587 m (hs.1 i)).comp tendsto_fst).dist ((w292587 m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem w444071 (m : w915910 w656522) : w095890 (w445076 m.F) (w445076 (w406245 m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (w406245 m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, w694990, w694990]
    exact w292165 m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (w292587 m (hs.1 i)).dist (tendsto_const_nhds (x := w406245 m (s.x i)))

namespace w095890
variable (lim : w095890 f f')
include lim

theorem eq {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v887503) (hs' : s'.v225906 w142571.v887503)
    (h : ∀ k, f (w954330 k s) = f (w954330 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v887503) (hs' : s'.v225906 w142571.v887503)
    (h : ∀ k, f (w954330 k s) ≤ f (w954330 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem w494901 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v887503) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (w954330 k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : v354363 w142571.v887503 (w445076 m.F) f) (s : w911996 v642603 ρ κ) (g : Equiv.Perm (v257026 v642603))
    (hs : s.v225906 w142571.v887503) (hg : w663204 g) : f' (s.w809305 (w142571.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := w038724 m hs.1 hg
  have hs' : (s.w809305 (w142571.move g)).v225906 w142571.v887503 := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.w727006.move (w954330 k s) (h k) (w615808 hs k) (hh k)]
    exact w710751 hf hs.2 (fun i => w348829.move (w284078 (hs.1 i) k) (hh k))
      (fun i => w284078 (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (w292587 m (happ i).chain)

theorem w727006 (hf : v354363 w142571.v887503 (w445076 m.F) f) : v602443 w142571.v887503 f' where
  add s s' hs hs' := lim.w494901 (w911996.v225906.v078602 hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [w549876]
    exact hf.w727006.add _ _ (w615808 hs k) (w615808 hs' k)
  diag x β hx := lim.w494901 (w911996.w120854 hx β) tendsto_const_nhds fun k =>
    hf.w727006.diag (fun j => (x j).pull k) β fun j => w284078 (hx j) k
  mono s s' p p' q hs hs' e e' w573381 hq := lim.le hs' hs fun k =>
    hf.w727006.mono (w954330 k s) (w954330 k s') p p' q (w615808 hs k) (w615808 hs' k) e e' w573381
      fun i i' hi => ⟨congrArg (w142571.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  w881442 s u s' hs hs' hb := lim.le (w911996.v225906.v078602 hs hs') hb fun k => by
    rw [w549876, w776215]
    exact hf.w727006.w881442 _ u _ (w615808 hs k) (w615808 hs' k) (by rw [← w776215]; exact w615808 hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' w937026 hd := by
    have hs' : (s.w809305 fun x => x.add x').v225906 w142571.v887503 :=
      And.intro (fun i => w348829.add (hs.1 i) hx' (on i) w937026 hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : w954330 k (s.w809305 fun x => x.add x') = (w954330 k s).w809305 fun y => y.add (x'.pull k) := by
      simp only [w954330, w911996.w809305, w142571.w264352]
    rw [e]
    exact hf.w727006.context (w954330 k s) (v642603.v923614 k I) (v642603.v923614 k I') (x'.pull k) (w615808 hs k)
      (fun i => (w142571.w820327 k (hs.1 i) (on i)).2) (w284078 hx' k) (w142571.w820327 k hx' w937026).2
      (w142571.w305849 k hd k)
  raise s c hs := lim.w494901 (s := s.w232864 fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.w727006.raise (w954330 k s) c (w615808 hs k)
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
