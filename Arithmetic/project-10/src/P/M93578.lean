module

public import P.M21534
public import P.M64361
import P.M12953

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 w322504

theorem w142571.w892331.w626937 {x : w142571 v642603} {I I' : Finset v642603} (h : x.w892331 I) (h' : x.w892331 I')
    (hd : Disjoint I I') : x = .v665726 := by
  have h₀ := h.v003453 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [w359708.v036177]
  split_ifs with ht
  · rw [h₀.neg t ht, w359708.w353080, inf_bot_eq]
  · exact top_unique (w359708.w033992.ge.trans (h₀.pos t (not_le.1 ht)))

theorem w142571.w410953 {I : Finset v642603} (hI : I.Nonempty) : w142571.F (w253013 I) ≠ .v665726 := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : w253013 I = ⊤ := by simpa [w142571.F, w142571.v665726, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : w253013 I (fun _ => 0) fun k => ⟨1, w855532.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using w359708.w947243.1 h₂ n hn

namespace w915910
variable (m : w915910 v642603)

abbrev w395860 (I : Finset v642603) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | v747052.v968609 (w127576 w142571.v887503 m.F I) ι S}
abbrev top (I : Finset v642603) : m.M.F := m.F (.F (w253013 I))

variable {I I' : Finset v642603} {x x' : w142571 v642603}
theorem w182554 (hx : x.v887503) (h : x.w892331 I) : w840016 (m.w395860 I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem w751546 (I : Finset v642603) : w840016 (m.w395860 I) (m.top I) :=
  m.w182554 (w142571.w687185 le_rfl) (w142571.w861120 le_rfl)
theorem w319030 (I : Finset v642603) : (m.top I).v463997 = 0 :=
  (m.rep.w499633 w348829 m.w218559 (w142571.w687185 le_rfl)).1
theorem w845842 (hI : I.Nonempty) (a : ℝ) : (m.top I).v008408 {a} = 0 :=
  m.rep.w409765 w348829 m.w218559 (w142571.w687185 le_rfl) (w142571.w410953 hI) a
theorem w570588 (I : Finset v642603) (ϱ : ℝ≥0) : m.F (w142571.v665726.lift ϱ I) = ϱ • m.top I := by
  rw [m.w022636 w348829.zero w142571.w413883, m.rep.zero, w360789]
theorem w647532 (h : x.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) (hc : (x.lift ϱ I).v887503) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.v737122, m.w022636 hc (h.lift w041845)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → w142571 v642603) (β : κ → ℝ)

def w548046 (I I' : Finset v642603) (ϱ w457498 : ℝ) : ℝ :=
  w083718 v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift w457498 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem w007541 (ϱ w457498 : ℝ) : m.w548046 v y y' β I I' ϱ w457498 = m.w548046 v y' y β I' I w457498 ϱ := by
  simp only [w548046, w661912 (m.F ((y _).lift ϱ I))]

variable {v y y'} (w573381 : w803745 v) (hd : Disjoint I I') (hy : ∀ i, (y i).w892331 I) (hy' : ∀ i, (y' i).w892331 I')
  {w150348 : ℝ} (h₀ : 0 ≤ w150348) (ch : ∀ ϱ ≥ w150348, ∀ i, ((y i).lift ϱ I).v887503) (ch' : ∀ ϱ ≥ w150348, ∀ i, ((y' i).lift ϱ I').v887503)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem w401311 {ϱ : ℝ} (w041845 : w150348 ≤ ϱ) : m.w548046 v y y' β I I' ϱ ϱ =
    w445076 m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : w911996 v642603 ρ κ).w809305 (w142571.lift ϱ (I ∪ I'))) := by
  rw [w694990, w548046]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ w041845 i) (ch' ϱ w041845 i) ((hy i).lift (h₀.trans w041845)) ((hy' i).lift (h₀.trans w041845)) hd,
    ← w142571.w326206 (hy i) (hy' i) hd (h₀.trans w041845)]
  rfl

include w573381
theorem w593505 {ϱ σ w457498 : ℝ} (w041845 : w150348 ≤ ϱ) (hσ : ϱ ≤ σ) (w213400 : w150348 ≤ w457498) :
    m.w548046 v y y' β I I' σ w457498 ≤ m.w548046 v y y' β I I' ϱ w457498 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := w237225 m.mass w573381 (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift w457498 I')) β
  rw [w560912.w064075, w319030, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [w548046]
  congr 1
  funext i
  rw [← m.w647532 (hy i) (h₀.trans w041845) (ch ϱ w041845 i)]
  exact Indep.w184614 (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _)
    ((m.w751546 I).smul (v747052.w192405 _) τ) (m.w182554 (ch ϱ w041845 i) ((hy i).lift (h₀.trans w041845)))
    (m.w182554 (ch' w457498 w213400 i) ((hy' i).lift (h₀.trans w213400)))

theorem w262064 {L : ℝ} (lim : Tendsto (fun ϱ => m.w548046 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ w457498 : ℝ}
    (w041845 : w150348 ≤ ϱ) (w213400 : w150348 ≤ w457498) : L ≤ m.w548046 v y y' β I I' ϱ w457498 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop w457498] with σ h h'
  refine (m.w593505 β w573381 hd hy hy' h₀ ch ch' w041845 h (w213400.trans h')).trans ?_
  rw [w007541, m.w007541 v y]
  exact m.w593505 β w573381 hd.symm hy' hy h₀ ch' ch w213400 h' w041845

theorem w026475 {L : ℝ} (lim : Tendsto (fun ϱ => m.w548046 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (w041845 : w150348 ≤ ϱ) {η : ℝ} (B : w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') ϱ η) :
    w083718 v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.w548046 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.w182554 (ch ϱ w041845 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.w182554 (ch' ϱ w041845 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, w150348 ≤ ϱ + σ := fun σ => w041845.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower w573381 _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper w573381 _ _ β s s'⟩
  · rw [m.w647532 (hy' i) ϱ.coe_nonneg (ch' ϱ w041845 i)]
    exact m.w182554 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.w647532 (hy i) ϱ.coe_nonneg (ch ϱ w041845 i),
      fun i => m.w647532 (hy' i) ϱ.coe_nonneg (ch' ϱ w041845 i)]
    exact m.w262064 β w573381 hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : w142571 v642603) : B.N.F :=
  if x = .v665726 then 0 else if x.w892331 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem w851108 : approx B .v665726 = 0 := ite_eq_left rfl

theorem w964770 (h : x.w892331 I) (hc : (x.lift ϱ I).v887503) : w840016 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.v665726 B.closed, B.steps _ (m.w182554 hc (h.lift ϱ.coe_nonneg))]

theorem w242515 (hd : Disjoint I I') (h : x.w892331 I') (hc : (x.lift ϱ I').v887503) :
    w840016 B.w218542 (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.v665726 B.closed', absurd (h₁.w626937 h hd) h₀,
    B.steps' _ (m.w182554 hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem w409580 (x : w142571 v642603) :
    dist (approx B x) (B.G (m.F ((if x.w892331 I then x else .v665726).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.w892331 I then .v665726 else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.w582571
  have h₃ := (w603083 _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := w933315 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [w360789, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [w570588, w570588]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ w142571.w413883) h
  · rw [w570588, w809199]; linarith
  · rw [w570588, w661912, w809199]; linarith

theorem v892800.v216107 {J : w473935 v642603} (w513829 : m.v892800 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ)
    (hs : s.v225906 fun x => x.w892331 I ∨ x.w892331 I') :
    Tendsto (fun n => w445076 (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have w573381 : w803745 v := hs.2
  set y : κ → w142571 v642603 := fun i => if (x i).w892331 I then x i else .v665726 with hy₀
  set y' : κ → w142571 v642603 := fun i => if (x i).w892331 I then .v665726 else x i with w616343
  have hy : ∀ i, (y i).w892331 I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, w142571.w413883]
  have hy' : ∀ i, (y' i).w892331 I' := fun i => by
    simp only [w616343]; split_ifs with h
    exacts [w142571.w413883, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, w616343]; split_ifs
    exacts [w142571.w020905 _, (w142571.add_comm' _ _).trans (w142571.w020905 _)]
  have on : w911996.w662836 ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨w150348, w970925⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).w284666).and
      (eventually_all.2 fun i => (hy' i).w284666)))
  have h₀ := (w970925 w150348 le_rfl).1
  have ch := fun ϱ h => (w970925 ϱ h).2.1
  have ch' := fun ϱ h => (w970925 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.w548046 v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (w513829 ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, w573381⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop w150348] with ϱ w041845
    rw [m.w401311 β hd hy hy' h₀ ch ch' w041845, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have w305471 : ∀ n : ℕ, |w445076 (approx (B n)) ⟨v, x, β⟩ - w083718 v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [w694990]
    refine (w292165 (B n).mass w573381 _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => w409580 (B n) (x i)
  have w865349 : ∀ᶠ n : ℕ in atTop, w150348 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop w150348
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [w865349] with n hn
    have h₁ := (m.w026475 β w573381 hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (w305471 n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [w865349] with n hn
    have h₁ := (m.w026475 β w573381 hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (w305471 n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end w915910
end w357961
