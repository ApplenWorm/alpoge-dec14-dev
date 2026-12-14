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
    R.C.v229830 (R.U (v121055 S h)) ∧ Tendsto (fun J => w322504.w553964 (S J)) σ.𝒰 (𝓝 (R.C.v857391 (R.U (v121055 S h)))) :=
  ⟨w161940 R h, w584413 R h ▸ w727262 S⟩
theorem w045163 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) (h' : ∀ J, A.v968609 (S' J))
    (e : Tendsto (fun J => w919496.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (v121055 S h) ≤ R.U (v121055 S' h') :=
  (w755402 R h h' e).ge.trans (R.mono (v290487 _ _ fun _ => inf_le_right))
theorem w006737 {l : w243668 A σ} (h : l.w909248) (l' : w243668 A σ) :
    ∃ l'' : w243668 A σ, l''.w909248 ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨v678372 l l', h.mono (w611988 l l'), w273717 R l l'⟩
theorem w078645 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) :
    ∃ l'' : w243668 A σ, l''.w909248 ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨v551651 l l', h.v551651 h', w834383 R h h'⟩
theorem w909248.v156606 {l : w243668 A σ} (h : l.w909248) (ϑ : ℝ) : (v156606 ϑ l).w909248 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (w799463 o (by linarith)).trans ((w806064 (-φ) ϑ o).2.trans (w005267 ϑ hφ))⟩
theorem w909248.v481252 {l : w243668 A σ} (h : l.w909248) (g : ℕ → w354531 v642603) : (v481252 g l).w909248 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, w408598 (A := A) (σ := σ) g ▸ w601800 g hφ⟩

def v566686 : Set R.C.X := {x | ∃ l : w243668 A σ, l.w909248 ∧ x.pt.1 = R.U l}
private theorem w050415 : R.C.v240138 {n | ∃ l : w243668 A σ, l.w909248 ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (w006737 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (w078645 R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  w857491 := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.v156606 (-ϑ), (neg_neg ϑ ▸ R.w565971 (-ϑ) l :).symm⟩
  ne := ⟨_, o, w685155, rfl⟩
theorem w210610 : w248633 (closure (v566686 R)) := (w050415 R).w560508
theorem w626733 {x : R.C.X} (hx : x ∈ closure (v566686 R)) (h0 : R.C.tow738040.w907786 x.pt.1 = 0) :
    x ∈ closure {x' ∈ v566686 R | R.C.tow738040.w907786 x'.pt.1 = 0} :=
  (w050415 R).w626733 hx h0

variable {𝔏 : Type} [w694147 𝔏] (𝔘 : w694147.v821677 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem w890611 : v296260 𝔏 = 1 := by
  rw [v296260, ← 𝔘.w263658]
  exact tendsto_nhds_unique (𝔘.w466224 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem w600340 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word w305471 using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (w919496.w015167 (tendsto_nhds_unique (𝔘.w953035 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => w919496.w678893 _ _) (fun J => (w305471 J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem w608276 : ∃ w199037 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.v229830 (w199037 S)) ∧ (∀ S, R.C.v857391 (w199037 S) = val S) ∧
    ∀ S (h : ∀ J, A.v968609 (S J)), w199037 (𝔘.cls S) = R.U (v121055 S h) := by
  choose rep word cls using w600340 𝔘
  refine ⟨⟨fun S => R.U (v121055 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (v816865 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact w045163 R _ _ (𝔘.w595163.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (v816865 R _ (word S)).2 (𝔘.w466224 (rep S))).trans (congrArg val (cls S))
  · exact w045163 R _ _ (𝔘.w595163.1 (cls _).le)
  · exact w045163 R _ _ (𝔘.w595163.1 (cls _).ge)
def w789162 : w877358 𝔏 := w877358.w317291 R.C (w890611 𝔘) (w608276 R 𝔘).choose (w608276 R 𝔘).choose_spec.1
  (w608276 R 𝔘).choose_spec.2.1
private theorem w521388 (β : ℝ) (S : 𝔏) : ∃ l, R.C.w857491 (-β) ((w789162 R 𝔘).w199037 S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := w600340 𝔘 S
  exact ⟨v156606 β (v121055 S h), (congrArg (R.C.w857491 (-β)) ((w608276 R 𝔘).choose_spec.2.2 S h)).trans (R.w565971 β _).symm⟩
private theorem w692399 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.v804745 r) :
    (w789162 R 𝔘).w893878 y ∈ closure (v566686 R) := by
  have lub := (w789162 R 𝔘).w255624 y hy
  have low : R.U (v156606 (-r) o) ≤ ((w789162 R 𝔘).w893878 y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, w877358.w557385]
    exact (R.w565971 (-r) o).trans (congrArg _ R.w231934)
  refine (w050415 R).v144617 (φ := r) (lub.2 ?_) ⟨_, ⟨_, w685155.v156606 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (w789162 R 𝔘).pure (y.step β)
      exact ((v556251.w369498 _ pure.1 v556251.w323218).2 (pure.2.1.trans_eq (v556251.w972527 _))).trans
        (v556251.w884251 (neg_le_neg h) v556251.w323218)
    · simp only [hr.high _ h, w877358.w422231, v556251.w831405]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := w521388 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := w006737 R (w685155.v156606 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem w009763 (y : w560912 𝔏) : (w789162 R 𝔘).w893878 y ∈ closure (v566686 R) := by
  have dense : y ∈ closure {y : w560912 𝔏 | (w789162 R 𝔘).w893878 y ∈ closure (v566686 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, w305471⟩ := y.w020530 hε
      ⟨y', w692399 R 𝔘 fin hr, w305471⟩
  exact (isClosed_closure.preimage (w789162 R 𝔘).w197083).closure_subset dense
def v485645 : w877358 𝔏 :=
  { w789162 R 𝔘 with
    B := closure (v566686 R), w014900 := w210610 R, w662393 := w009763 R 𝔘 }
theorem w475808 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.v968609 (S J)) : (v485645 R 𝔘).w199037 (𝔘.cls S) = R.U (v121055 S h) :=
  (w608276 R 𝔘).choose_spec.2.2 S h

private theorem w785283 (g : ℕ → w354531 v642603) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have w553964 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.w610832 (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.w364122 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [w553964, w553964, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.w165905, w553964]
  · rw [← 𝔘.w263658, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).w922136)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).w102243 _ _)

theorem w139809 (a : R.C.w696799 (ℕ → w354531 v642603)) (ha : ∀ g l, a.app g (R.U l) = R.U (v481252 g l)) (g : ℕ → w354531 v642603) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : w560912 𝔏 → w560912 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (v485645 R 𝔘).v885041 (γ y) = a.w640331 g ((v485645 R 𝔘).v885041 y) ∧
        (v485645 R 𝔘).b (γ y) (a.w640331 g n) = (v485645 R 𝔘).b y n := by
  obtain ⟨γ₀, cls, w573381, ht, hi⟩ := w785283 𝔘 g
  have iso : Isometry (w560912.v470658 γ₀ w573381 ht) := .of_dist_eq (w560912.w269363 γ₀ w573381 ht hi)
  have w199037 : ∀ S, (v485645 R 𝔘).w199037 (γ₀ S) = a.app g ((v485645 R 𝔘).w199037 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := w600340 𝔘 S
    rw [cls, w475808 R 𝔘 S h, w475808 R 𝔘 _ fun J => w450670 _ (h J), ha, w161049]
  refine ⟨γ₀, w560912.v470658 γ₀ w573381 ht, cls, fun _ _ => rfl, iso, (v485645 R 𝔘).w635701 _ (a.w733720 g) _
    iso.continuous (w560912.w903514 γ₀ w573381 ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [w560912.w219048, w560912.w219048, w560912.w274516]
    rfl
  · have lub := (v485645 R 𝔘).w255624 (w560912.v470658 γ₀ w573381 ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [w560912.w040377, w199037] at lub
    refine v887503.ext (Subtype.ext (a.w786141 g (fun β => R.C.w647272 _ _ ((v485645 R 𝔘).pure _).1)
      (R.C.w455080 _ ((v485645 R 𝔘).w893878 y).pt.2) (R.C.w455080 _ ((v485645 R 𝔘).w893878 _).pt.2) ((v485645 R 𝔘).w255624 y hy) ?_))
    simp only [a.w857491 g _ _ ((v485645 R 𝔘).pure _).1]
    exact lub
theorem w260082 (a : R.C.w696799 (ℕ → w354531 v642603)) (ha : ∀ g l, a.app g (R.U l) = R.U (v481252 g l)) (g : ℕ → w354531 v642603)
    {x : R.C.X} (hx : x ∈ closure (v566686 R)) : a.w640331 g x ∈ closure (v566686 R) :=
  map_mem_closure (a.w733720 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨v481252 g l, h.v481252 g, (congrArg (a.app g) e).trans (ha g l)⟩

end w243668
end w357961
