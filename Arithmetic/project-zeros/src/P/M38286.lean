module

public import P.M12190
public import P.M18843
import P.M06998
import P.M37816
import P.M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766} {d : v622112 A} (R : (v956908 d σ).Real)

theorem v816865 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.v968609 (S J)) :
    R.C.v229830 (R.U (v121055 S h)) ∧
      Tendsto (fun J => w322504.w553964 (S J)) σ.𝒰 (𝓝 (R.C.v857391 (R.U (v121055 S h)))) := by
  exact ⟨w161940 R h, w584413 R h ▸ w727262 S⟩
theorem w045163 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (e : Tendsto (fun J => w919496.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (v121055 S h) ≤ R.U (v121055 S' h') := by
  exact w755402 R h h' e ▸ R.mono (v290487 _ _ fun _ => inf_le_right)
theorem w006737 {l : w243668 A σ} (h : l.w909248) (l' : w243668 A σ) :
    ∃ l'' : w243668 A σ, l''.w909248 ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨v678372 l l', h.mono (w611988 l l'), w273717 R l l'⟩
theorem w078645 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) :
    ∃ l'' : w243668 A σ, l''.w909248 ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨v551651 l l', h.v551651 h', w834383 R h h'⟩
theorem w909248.v156606 {l : w243668 A σ} (h : l.w909248) (ϑ : ℝ) : (v156606 ϑ l).w909248 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (w806064 (-φ) ϑ o).2.trans (w005267 ϑ hφ)⟩
theorem w909248.v481252 {l : w243668 A σ} (h : l.w909248) (g : ℕ → w354531 v642603) : (v481252 g l).w909248 := by
  exact h.imp fun φ hφ => (w601800 g hφ).trans' (congrArg (w243668.v156606 (-φ)) (w408598 g)).ge
def v566686 : Set R.C.X := {x | ∃ l : w243668 A σ, l.w909248 ∧ x.pt.1 = R.U l}
private theorem w050415 : R.C.v240138 {n | ∃ l : w243668 A σ, l.w909248 ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, w685155, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (w006737 R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (w078645 R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.v156606 (-ϑ), (neg_neg ϑ ▸ R.w565971 (-ϑ) l).symm⟩
theorem w210610 : w248633 (closure (v566686 R)) := by
  exact (w050415 R).w560508
theorem w626733 {x : R.C.X} (hx : x ∈ closure (v566686 R))
    (h0 : R.C.tow738040.w907786 x.pt.1 = 0) :
    x ∈ closure {x' ∈ v566686 R | R.C.tow738040.w907786 x'.pt.1 = 0} := by
  exact (w050415 R).w626733 hx h0
variable {𝔏 : Type} [w694147 𝔏] (𝔘 : w694147.v821677 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem w890611 : v296260 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.w702817 (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem w600340 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (w919496.w015167 (tendsto_nhds_unique (𝔘.w953035 S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => w919496.w678893 _ _) ?_
    (by simpa using σ.v951855 1)
  filter_upwards [σ.v543941] with J w513829
  refine (hd J).le.trans ?_
  rw [abs_of_pos w513829]
  exact inv_anti₀ w513829 (by linarith)
theorem w608276 : ∃ w199037 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.v229830 (w199037 S)) ∧
    (∀ S, R.C.v857391 (w199037 S) = val S) ∧
    ∀ S (h : ∀ J, A.v968609 (S J)), w199037 (𝔘.cls S) = R.U (v121055 S h) := by
  choose rep hw hc using w600340 𝔘
  exact ⟨⟨fun S => R.U (v121055 (rep S) (hw S)), fun S S' hS => w045163 R _ _
    (𝔘.w595163.1 (by simpa only [hc] using hS))⟩, fun S => w161940 R _,
    fun S => (w584413 R _).trans ((𝔘.w165905 _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (w045163 R _ _ (𝔘.w595163.1 (hc _).le))
      (w045163 R _ _ (𝔘.w595163.1 (hc _).ge))⟩
def w789162 : w877358 𝔏 := w877358.w317291 R.C (w890611 𝔘) (w608276 R 𝔘).choose
  (w608276 R 𝔘).choose_spec.1
  (w608276 R 𝔘).choose_spec.2.1
private theorem w521388 (β : ℝ) (S : 𝔏) : ∃ l, R.C.w857491 (-β) ((w789162 R 𝔘).w199037 S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := w600340 𝔘 S
  exact ⟨v156606 β (v121055 S' h),
    (congrArg _ ((w608276 R 𝔘).choose_spec.2.2 S' h)).trans (R.w565971 β _).symm⟩
private theorem w692399 {y : w560912 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.v804745 r) :
    (w789162 R 𝔘).w893878 y ∈ closure (v566686 R) := by
  have w919567 : ∀ ϑ (l : w243668 A σ), R.U (v156606 ϑ l) = R.C.w857491 (-ϑ) (R.U l) := R.w565971
  have w752047 : R.U (o : w243668 A σ) = R.C.o := R.w231934
  have lub := (w789162 R 𝔘).w255624 y hy
  have lo : R.U (v156606 (-r) o) ≤ ((w789162 R 𝔘).w893878 y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (w789162 R 𝔘).w557385, w919567, w752047] <;> rfl⟩
  refine (w050415 R).v144617 (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.w857491 (-β) ((w608276 R 𝔘).choose (y.step β)) ≤ R.C.w857491 (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := w600340 𝔘 (y.step β)
      rw [← e, (w608276 R 𝔘).choose_spec.2.2 S h, ← w919567, ← w752047, ← w919567]
      exact R.mono ((w005267 β (w607749 h)).trans (w799463 o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (w789162 R 𝔘).w422231).trans (v556251.w831405 _)).le.trans bot_le
  · obtain ⟨l, e⟩ := w521388 R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := w006737 R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem w009763 (y : w560912 𝔏) : (w789162 R 𝔘).w893878 y ∈ closure (v566686 R) := by
  have cl : IsClosed {y | (w789162 R 𝔘).w893878 y ∈ closure (v566686 R)} :=
    isClosed_closure.preimage (w789162 R 𝔘).w197083
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := w560912.w020530 y hε; ⟨z, w692399 R 𝔘 hz hr, d⟩)
def v485645 : w877358 𝔏 :=
  { w789162 R 𝔘 with
    B := closure (v566686 R), w014900 := w210610 R, w662393 := w009763 R 𝔘 }
theorem w475808 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.v968609 (S J)) :
    (v485645 R 𝔘).w199037 (𝔘.cls S) = R.U (v121055 S h) := by
  exact (w608276 R 𝔘).choose_spec.2.2 S h
private theorem w785283 (g : ℕ → w354531 v642603) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.w364122 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [w322504.w230914, A.w610832, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.w165905, w322504.w230914, A.w610832]
  · rw [← 𝔘.w263658, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem w139809 (a : R.C.w696799 (ℕ → w354531 v642603)) (ha : ∀ g l, a.app g (R.U l) = R.U (v481252 g l))
    (g : ℕ → w354531 v642603) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : w560912 𝔏 → w560912 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (v485645 R 𝔘).v885041 (γ y) = a.w640331 g ((v485645 R 𝔘).v885041 y) ∧
        (v485645 R 𝔘).b (γ y) (a.w640331 g n) = (v485645 R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, w573381, ht, hi⟩ := w785283 𝔘 g
  have w640775 : ∀ S, (v485645 R 𝔘).w199037 (γ₀ S) = a.app g ((v485645 R 𝔘).w199037 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := w600340 𝔘 S
    rw [h₀, w475808 R 𝔘 _ (fun J => w450670 _ (h J)), w475808 R 𝔘 S h, ha, w161049]
  refine ⟨γ₀, w560912.v470658 γ₀ w573381 ht, h₀, fun _ _ => rfl, w560912.w371787 γ₀ w573381 ht hi,
    fun y n => (v485645 R 𝔘).w635701 _ (a.w733720 g) _
      (w560912.w371787 γ₀ w573381 ht hi).continuous
      (w560912.w903514 _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [w560912.w219048, w560912.w219048, w560912.w274516]
    rfl
  · have hy' : (Set.range (w560912.v470658 γ₀ w573381 ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine v887503.ext (Subtype.ext (a.w786141 g
      (fun β => R.C.w647272 _ _ ((v485645 R 𝔘).pure _).1)
      (R.C.w455080 _ ((v485645 R 𝔘).w893878 y).pt.2) (R.C.w455080 _ ((v485645 R 𝔘).w893878 _).pt.2)
      ((v485645 R 𝔘).w255624 y hy) ?_))
    simp only [a.w857491 g _ _ ((v485645 R 𝔘).pure _).1, ← w640775]
    exact (v485645 R 𝔘).w255624 _ hy'
theorem w260082 (a : R.C.w696799 (ℕ → w354531 v642603)) (ha : ∀ g l, a.app g (R.U l) = R.U (v481252 g l))
    (g : ℕ → w354531 v642603)
    {x : R.C.X} (hx : x ∈ closure (v566686 R)) : a.w640331 g x ∈ closure (v566686 R) := by
  exact map_mem_closure (a.w733720 g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.v481252 g, by rw [← ha, ← e]; rfl⟩
end w243668
end w357961
