module
public import P.M02714
public import P.M72889
public import P.M35644
public import P.M75375
public import P.M28661
public import P.M73749
public import P.M58993
public import P.M49428

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w357961.w080701
open w920300.w196431.w578569

variable {K : Type} [Field K] (W : w058570 K)

def w215091 (I : Finset v642603) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  v747052.v968609 {U | ∃ (x : w142571 v642603) (a : ℝ), x.w892331 I ∧ U = (W.F x).step a} κ S

def w237249 : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.v968609 S' ∧ w919496.v560712 S S' < ε

theorem w782609 {I J : Finset v642603} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : w215091 W I S) : w215091 W J S := by
  unfold w215091 at hS ⊢
  refine w290311 ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.v426630 hIJ, hU⟩

theorem w669014 {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.v968609 S) : ∃ I, w215091 W I S := by
  unfold w058570.v968609 at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, v747052.v968609.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, v747052.v968609.bot ι⟩
  | inf _ _ w615803 w941401 =>
    obtain ⟨I, hA⟩ := w615803
    obtain ⟨J, hB⟩ := w941401
    exact ⟨I ∪ J, v747052.v968609.inf (w782609 W Finset.subset_union_left hA)
      (w782609 W Finset.subset_union_right hB)⟩
  | sup _ _ w615803 w941401 =>
    obtain ⟨I, hA⟩ := w615803
    obtain ⟨J, hB⟩ := w941401
    exact ⟨I ∪ J, v747052.v968609.sup (w782609 W Finset.subset_union_left hA)
      (w782609 W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, v747052.v968609.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, v747052.v968609.comap t hA⟩

theorem w934257 {I : Finset v642603} {g : w354531 v642603} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : w215091 W I S) : w215091 W I ((W.act.hom g).app κ S) := by
  unfold w215091 at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.w844495 g x a ⟨I, hx⟩]
    exact v747052.v968609.gen ⟨x.move g.1, a, hx.move (Renaming.w901088 hg).1 (Renaming.w901088 hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact v747052.v968609.bot ι
  | inf _ _ w615803 w941401 => rw [InfHomClass.map_inf]; exact v747052.v968609.inf w615803 w941401
  | sup _ _ w615803 w941401 => rw [SupHomClass.map_sup]; exact v747052.v968609.sup w615803 w941401
  | map t _ ih => rw [(W.act.hom g).w169061]; exact v747052.v968609.map t ih
  | comap t _ ih => rw [(W.act.hom g).w884161]; exact v747052.v968609.comap t ih

abbrev w172940 : Type := {p : w142571 v642603 × ℝ // p.1.v818032}

def w870789 (o : Option w172940) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def w746066 (o : Option w172940) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.v003468 0)).step p.1.2

theorem w171947 {ι : Type} [Finite ι] (a : ι → Option w172940) :
    ∃ s : w354531 v642603, ∀ i, w746066 W (a i) = (W.act.hom s).app Unit (w870789 W (a i)) := by
  obtain ⟨I, hI⟩ := w142571.w181075 (fun i => (a i).elim w142571.v665726 fun p => p.1.1) (fun i => by
    show ((a i).elim w142571.v665726 fun p => p.1.1).v818032
    cases a i with
    | none => exact ⟨∅, w142571.w413883⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := w468103 I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim w142571.v665726 fun p => p.1.1).w892331 I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.w892331 I at hx
    show (W.F (p.1.1.v003468 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.w844495 s p.1.1 p.1.2 p.2, w145905 hx hs hσ]

theorem w321935 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option w172940) (t : Matrix κ ι K) :
    w322504.w553964 (M := W.M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (w870789 W (a i))) =
      w322504.w553964 (M := W.M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (w746066 W (a i))) := by
  obtain ⟨s, hs⟩ := w171947 W a
  have hk : w322504.w289513 (W.act.hom s) := fun ι _ S => W.w610832 s ι S
  have e : (⨆ i, v747052.Sub.v345744 (fun k => t k i) (w746066 W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, v747052.Sub.v345744 (fun k => t k i) (w870789 W (a i))) := by
    rw [hk.w962411]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).w169061 _ _).symm
  rw [e, W.w610832]

theorem w456796 {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, w919496.v560712 (f a) (f b) = w919496.v560712 a b) (hf' : ∀ a b, w919496.v560712 (f' a) (f' b) = w919496.v560712 a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, w919496.v560712 a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc w919496.v560712 (f a) (f' a) ≤ w919496.v560712 (f a) (f b) + w919496.v560712 (f b) (f' a) := w919496.w654087 _ _ _
    _ = w919496.v560712 a b + w919496.v560712 a b := by rw [hf, h b hb, hf', w919496.w640794 b a]
    _ < 0 + ε := by linarith

theorem w857738 (χ : W.M.tov747052.Hom W.M.tov747052)
    (hχ : ∀ (I : Finset v642603) (s : w354531 v642603) (σ : Equiv.Perm v642603),
      (∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = v642603.v602423 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), w215091 W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : w354531 v642603) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.v968609 S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (v602423 g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := w669014 W hS
  obtain ⟨J, w513829⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := w468103 (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := w513829.mono Finset.subset_union_right
  have hS' : w215091 W (I ∪ J) S := w782609 W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (w934257 W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← w617525 hg σ s hs hσ, inv_mul_cancel_right]

theorem w971672 (hd : w237249 W) :
    ∃ cp : W.M.tov747052.Hom W.M.tov747052, w322504.w289513 cp ∧
      (∀ (I : Finset v642603) (s : w354531 v642603) (σ : Equiv.Perm v642603),
        (∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = v642603.v602423 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), w215091 W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (v602423 g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      w919496.v510590 (L := W.M.Sub ι) {A | v747052.v968609 (Set.range (w870789 W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [w919496.v510590, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', w290311 ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := w322504.w876884 (M := W.M) (N := W.M) (U := w870789 W) (V := w746066 W)
    rfl rfl (fun a t => w321935 W a t) hgen
  have h2 : ∀ (I : Finset v642603) (s : w354531 v642603) (σ : Equiv.Perm v642603),
      (∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = v642603.v602423 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), w215091 W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold w215091 at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.v003468 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.w844495 s x a ⟨I, hx⟩, w145905 hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ w615803 w941401 => rw [InfHomClass.map_inf, InfHomClass.map_inf, w615803, w941401]
    | sup _ _ w615803 w941401 => rw [SupHomClass.map_sup, SupHomClass.map_sup, w615803, w941401]
    | map t _ ih => rw [χ.w169061, (W.act.hom s).w169061, ih]
    | comap t _ ih => rw [χ.w884161, (W.act.hom s).w884161, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : w322504.w289513 (W.act.hom g) := fun ι _ S => W.w610832 g ι S
  have hg' : w322504.w289513 (W.act.hom (v602423 g)) := fun ι _ S => W.w610832 (v602423 g) ι S
  exact w456796 W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (v602423 g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.v560712, hg.v560712]) (fun a b => by simp only [hk.v560712, hg'.v560712])
    (D := {S | W.v968609 S}) (fun a ε hε => hd κ a ε hε) (fun b hb => w857738 W χ h2 g hb) S

variable {W} (hd : w237249 W)

def v879687 : W.M.tov747052.Hom W.M.tov747052 := (w971672 W hd).choose

theorem w971034 : w322504.w289513 (v879687 hd) := (w971672 W hd).choose_spec.1

def w857936 (y : W.M.F) : W.M.F := w322504.w842033 (v879687 hd) (fun A => w971034 hd Unit A) y

theorem w853017 {I S₀ : Finset v642603} {σ : Equiv.Perm v642603} {s : w354531 v642603}
    (hs : ∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = v642603.v602423 0 n)
    (w209012 : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : w964890 I y) : w857936 hd y = s • y := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w857936, w322504.w829031, w058570.v050755, w058570.w372066]
  have hfix : ∀ (h : w354531 v642603) (J : Finset v642603), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh w513829 => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh w513829)
    simpa only [w058570.v050755, w058570.w372066] using e
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := w669014 W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := w468103 (K' ∪ I)
  have hcp : (v879687 hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (w971672 W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (w782609 W Finset.subset_union_left hK')
  have w513829 : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    w072868 hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) w209012 hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ w513829 Finset.disjoint_sdiff]
  have hka : w322504.w289513 (W.act.hom s') := fun ι _ S => W.w610832 s' ι S
  calc w919496.v560712 ((v879687 hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ w919496.v560712 ((v879687 hd).app Unit (y.step a)) ((v879687 hd).app Unit S') +
        w919496.v560712 ((v879687 hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := w919496.w654087 _ _ _
    _ = w919496.v560712 (y.step a) S' + w919496.v560712 S' (y.step a) := by
        rw [(w971034 hd).v560712, hcp, ← hss, hka.v560712]
    _ < 0 + ε := by rw [w919496.w640794 S']; linarith

theorem w905444 (I : Finset v642603) : ∃ g : w354531 v642603, ∀ y : W.M.F, w964890 I y → w857936 hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, w209012⟩ := w468103 I
  exact ⟨s, fun y hy => w853017 hd hs hσ w209012 hy⟩

theorem w592953 (g : w354531 v642603) (y : W.M.F) : w857936 hd (g • y) = v602423 g • w857936 hd y := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w857936, w322504.w829031, w058570.v050755, w058570.w372066]
  exact (w971672 W hd).choose_spec.2.2 g (y.step a)

theorem w166595 {I : Finset v642603} {y : W.M.F} (hy : w964890 I y) :
    w964890 (I.image (v642603.v602423 0)) (w857936 hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, w209012⟩ := w468103 I
  rw [w853017 hd hs hσ w209012 hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := w959297 hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (v642603.v602423 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end w920300.w196431
