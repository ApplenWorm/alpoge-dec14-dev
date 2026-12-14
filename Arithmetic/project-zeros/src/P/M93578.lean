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
  funext t
  rw [w359708.v036177]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact w359708.w741378.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact w359708.w741378.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let w354301 : v257026 v642603 := fun n => if n ∈ I then ω n else ω' n
    have e₁ : w253013 I ω w354301 := w359708.w947243.2 fun n hn => by simp [w354301, hn]
    have e₂ : w253013 I' w354301 ω' := w359708.w947243.2 fun n hn => by
      simp [w354301, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem w142571.w410953 {I : Finset v642603} (hI : I.Nonempty) : w142571.F (w253013 I) ≠ .v665726 := by
  intro h
  have e := congrFun h 1
  norm_num [w142571.v665726, w142571.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := w855532.two_le n
  let ω : v257026 v642603 := fun k => ⟨0, by have := w855532.two_le k; omega⟩
  let ω' : v257026 v642603 := Function.update ω n ⟨1, by omega⟩
  have : w253013 I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (w359708.w947243.1 this n hn)
  simp [ω', ω] at this
  omega

namespace w915910
variable (m : w915910 v642603)

abbrev w395860 (I : Finset v642603) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | v747052.v968609 (w127576 w142571.v887503 m.F I) ι S}
abbrev top (I : Finset v642603) : m.M.F := m.F (.F (w253013 I))

variable {I I' : Finset v642603} {x x' : w142571 v642603}
theorem w182554 (hx : x.v887503) (h : x.w892331 I) : w840016 (m.w395860 I) (m.F x) :=
  fun a => v747052.v968609.gen ⟨x, a, hx, h, rfl⟩
theorem w751546 (I : Finset v642603) : w840016 (m.w395860 I) (m.top I) :=
  m.w182554 (w142571.w687185 le_rfl) (w142571.w861120 le_rfl)
theorem w319030 (I : Finset v642603) : (m.top I).v463997 = 0 :=
  ((w159699.v075138 m.mass w348829 m.normal).2.1 _ (w142571.w687185 le_rfl)).1
theorem w845842 (hI : I.Nonempty) (a : ℝ) : (m.top I).v008408 {a} = 0 :=
  m.rep.w409765 w348829 m.w218559 (w142571.w687185 le_rfl) (w142571.w410953 hI) a
theorem w570588 (I : Finset v642603) (ϱ : ℝ≥0) : m.F (w142571.v665726.lift ϱ I) = ϱ • m.top I := by
  rw [m.w022636 w348829.zero w142571.w413883 ϱ,
    (w159699.v075138 m.mass w348829 m.normal).1, w903466.w360789]
theorem w647532 (h : x.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) (hc : (x.lift ϱ I).v887503) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.v737122 ϱ τ]
  exact (m.w022636 hc (h.lift w041845) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → w142571 v642603) (β : κ → ℝ)

def w548046 (I I' : Finset v642603) (ϱ w457498 : ℝ) : ℝ :=
  w083718 v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift w457498 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem w007541 (ϱ w457498 : ℝ) : m.w548046 v y y' β I I' ϱ w457498 = m.w548046 v y' y β I' I w457498 ϱ :=
  congrArg (fun z => w083718 v z β) (funext fun _ => w903466.w661912 _ _)

variable {v y y'} (w573381 : w803745 v) (hd : Disjoint I I') (hy : ∀ i, (y i).w892331 I) (hy' : ∀ i, (y' i).w892331 I')
  {w150348 : ℝ} (h₀ : 0 ≤ w150348) (ch : ∀ ϱ ≥ w150348, ∀ i, ((y i).lift ϱ I).v887503) (ch' : ∀ ϱ ≥ w150348, ∀ i, ((y' i).lift ϱ I').v887503)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem w401311 {ϱ : ℝ} (w041845 : w150348 ≤ ϱ) : m.w548046 v y y' β I I' ϱ ϱ =
    w445076 m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : w911996 v642603 ρ κ).w809305 (w142571.lift ϱ (I ∪ I'))) := by
  have w729198 := h₀.trans w041845
  rw [w548046, w694990]
  refine congrArg (fun z => w083718 v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [w142571.w326206 (hy i) (hy' i) hd w729198,
    m.add I I' _ _ (ch ϱ w041845 i) (ch' ϱ w041845 i) ((hy i).lift w729198) ((hy' i).lift w729198) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem w558162 {ϱ w457498 : ℝ} (w041845 : w150348 ≤ ϱ) (w213400 : w150348 ≤ w457498) (τ : ℝ≥0) :
    m.w548046 v y y' β I I' (ϱ + τ) w457498 =
      w083718 v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift w457498 I'))) β := by
  have w729198 := h₀.trans w041845
  rw [w548046]
  refine congrArg (fun z => w083718 v z β) (funext fun i => ?_)
  rw [← m.w647532 (hy i) w729198 (ch ϱ w041845 i) τ]
  exact w322504.Indep.w184614 (fun S hS T hT => m.prod I I' hd S T hS hT)
    (v747052.w192405 _) (v747052.w192405 _)
    ((m.w751546 I).smul (v747052.w192405 _) τ)
    (m.w182554 (ch ϱ w041845 i) ((hy i).lift w729198))
    (m.w182554 (ch' w457498 w213400 i) ((hy' i).lift (h₀.trans w213400)))

include w573381
theorem w593505 {ϱ σ w457498 : ℝ} (w041845 : w150348 ≤ ϱ) (hσ : ϱ ≤ σ) (w213400 : w150348 ≤ w457498) :
    m.w548046 v y y' β I I' σ w457498 ≤ m.w548046 v y y' β I I' ϱ w457498 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := w558162 m (v := v) β hd hy hy' h₀ ch ch' w041845 w213400
  have w636031 := add 0
  rw [NNReal.coe_zero, add_zero] at w636031
  rw [add, w636031]
  exact w795463 m.mass w573381 (m.w319030 I) _ β (zero_le : 0 ≤ τ)

theorem w262064 {L : ℝ} (lim : Tendsto (fun ϱ => m.w548046 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ w457498 : ℝ}
    (w041845 : w150348 ≤ ϱ) (w213400 : w150348 ≤ w457498) : L ≤ m.w548046 v y y' β I I' ϱ w457498 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop w457498] with s h₁ h₂
  calc _ ≤ m.w548046 v y y' β I I' ϱ s :=
        w593505 m β w573381 hd hy hy' h₀ ch ch' w041845 h₁ (w213400.trans h₂)
    _ ≤ _ := by
        simpa only [w007541 m v y'] using w593505 m β w573381 hd.symm hy' hy h₀ ch' ch w213400 h₂ w041845

theorem w026475 {L : ℝ} (lim : Tendsto (fun ϱ => m.w548046 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (w041845 : w150348 ≤ ϱ) {η : ℝ} (B : w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') ϱ η) :
    w083718 v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.w548046 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have w537118 := fun i => m.w182554 (ch ϱ w041845 i) ((hy i).lift ϱ.2)
  have w582664 := fun i => m.w182554 (ch' ϱ w041845 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, w150348 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg w041845 τ.2
  refine ⟨B.lower w573381 _ _ β w537118 w582664 (fun σ i => ?_) L (fun τ σ => ?_), B.upper w573381 _ _ β w537118 w582664⟩
  · convert m.w182554 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.w647532 (hy' i) ϱ.2 (ch' ϱ w041845 i) σ
  · convert w262064 m β w573381 hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => w083718 v z β) (funext fun i => congrArg₂ w903466.box
      (m.w647532 (hy i) ϱ.2 (ch ϱ w041845 i) τ) (m.w647532 (hy' i) ϱ.2 (ch' ϱ w041845 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : w142571 v642603) : B.N.F :=
  if x = .v665726 then 0 else if x.w892331 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem w851108 : approx B .v665726 = 0 := by
  simp [approx]

theorem w964770 (h : x.w892331 I) (hc : (x.lift ϱ I).v887503) : w840016 B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact w840016.v665726 B.closed
  · exact B.steps _ (m.w182554 hc (h.lift ϱ.2))

theorem w242515 (hd : Disjoint I I') (h : x.w892331 I') (hc : (x.lift ϱ I').v887503) :
    w840016 B.w218542 (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact w840016.v665726 B.closed'
  · exact absurd (h1.w626937 h hd) h0
  · exact B.steps' _ (m.w182554 hc (h.lift ϱ.2))

open Classical in
theorem w409580 (x : w142571 v642603) :
    dist (approx B x) (B.G (m.F ((if x.w892331 I then x else .v665726).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.w892331 I then .v665726 else x).lift ϱ I'))) ≤ 2 * η := by
  have w512593 : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .v665726
  ·
    subst h0
    simp only [ite_self, m.w570588]
    have := w903466.w933315 (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [w903466.w360789, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.w582571).trans_eq (two_mul η).symm)
  · by_cases h : x.w892331 I
    · simp only [h0, h, ite_false, ite_true, m.w570588, w903466.w809199]
      linarith [B.w582571]
    · simp only [h0, h, ite_false, m.w570588, w903466.w661912 (B.G _), w903466.w809199]
      linarith [B.small]

theorem v892800.v216107 {J : w473935 v642603} (w513829 : m.v892800 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ)
    (hs : s.v225906 fun x => x.w892331 I ∨ x.w892331 I') :
    Tendsto (fun n => w445076 (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, w573381⟩ := hs
  let y : κ → w142571 v642603 := fun i => if (s.x i).w892331 I then s.x i else .v665726
  let y' : κ → w142571 v642603 := fun i => if (s.x i).w892331 I then .v665726 else s.x i
  have hy : ∀ i, (y i).w892331 I := fun i => by
    by_cases h : (s.x i).w892331 I <;> simp [y, h, w142571.w413883]
  have hy' : ∀ i, (y' i).w892331 I' := fun i => by
    by_cases h : (s.x i).w892331 I <;> simp [y', h, w142571.w413883, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).w892331 I <;> simp [y, y', h, w142571.w020905, w142571.add_comm' w142571.v665726]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).w284666).and
    ((eventually_all.2 fun i => (hy' i).w284666).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.w548046 s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (w513829 s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), w573381⟩ fun i => (hx i).elim
      (·.v426630 Finset.subset_union_left) (·.v426630 Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ w041845
    rw [w401311 m s.β hd hy hy' h₀ ch ch' w041845]
    simp only [hsum]
  have err (n : ℕ) : |w445076 (approx (B n)) s - w083718 s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [w694990]
    refine (w292165 (B n).mass w573381 _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => w409580 (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.w548046 s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := w026475 m s.β w573381 hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end w915910
end w357961
