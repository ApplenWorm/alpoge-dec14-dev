module

public import P.M51024
public import P.M69934
public import P.M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : w322504.{0} K}

theorem w413899 (j : N.tov747052.Hom M.tov747052) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.tov747052.Hom M.tov747052) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.tov747052.Hom N.tov747052, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.w107827, hf, hf, hf, φ.w107827]
  · exact (hf ι _).trans (by rw [j.w102243, φ.w102243]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.w922136, φ.w922136])
  · exact (hf ι _).trans (by rw [j.w696044, φ.w696044])
  · exact (hf _ _).trans (by rw [j.w169061, φ.w169061]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.w884161, φ.w884161]; exact congrArg _ (hf _ A).symm)

theorem w967016 (a : w696799 G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : w696799 G (M.gen 𝒰)) (j : w024512 a₀ a), j.hom = M.w831806 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.w831806 𝒰).app ι) :=
    fun ι _ => w322504.w166532 _ (M.w568828 𝒰)
  choose ψ hψ using fun g => w413899 (M.w831806 𝒰) inj ((a.hom g).comp (M.w831806 𝒰)) fun ι _ A =>
    (M.w192982 𝒰).2 (w322504.w197793 (a.w553964 g ι) (h g) ((M.w192982 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.w831806 𝒰, fun ι _ => M.w568828 𝒰, hψ⟩, rfl⟩
  · rw [hψ, v747052.Hom.v179357, a.one]
  · rw [hψ, hψ, v747052.Hom.v179357, v747052.Hom.v179357, hψ, v747052.Hom.v179357, a.mul]
  · rw [← M.w568828 𝒰, hψ, v747052.Hom.v179357, a.w553964, M.w568828]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062

theorem v287062.v768555 (j : w024512 b a) (X : v287062 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.w392085)
    (hH : ∀ φ, w736061 p φ → X.H φ ∈ Set.range j.w392085) : ∃ Y : v287062 b, Eqv (Y.w386463 j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.w392085 := (w673103 _ _).injective
  have w772004 : ∀ {v}, v ≠ 0 → j.w392085 (Function.invFun j.w392085 (X.F v)) = X.F v :=
    fun w573381 => Function.invFun_eq (hF _ w573381)
  have w239445 : ∀ {φ}, w736061 p φ → j.w392085 (Function.invFun j.w392085 (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.w392085 (x ⊞₂ y) = j.w392085 x ⊞₂ j.w392085 y := w127528 _ _
  have w383751 : ∀ x y, w530770 x y = w530770 (j.w392085 x) (j.w392085 y) := fun x y => (w314965 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
  have w576212 : w736061 p (w864331 p 0 + w864331 p 1) := by
    rw [← w836425, ← w836425, ← w310011]
    exact w883922 e₀₁
  refine ⟨{ F v := Function.invFun j.w392085 (X.F v)
            H φ := Function.invFun j.w392085 (X.H φ)
            w062493 g d hd := inj ?_
            w985462 g φ hφ := inj ?_
            w306921 c d hc := by rw [X.w306921 c d hc]
            w524043 c φ hc := by rw [X.w524043 c φ hc]
            mean := ?_
            w224517 := (w253856 j.hom (j.w553964 Unit)).1 ?_
            w365569 := ?_
            w748445 := ?_
            w332361 := ?_
            w357752 := inj ?_
            w958428 := inj ?_ }, w772004 (v107074 0), w239445 (w689043 0)⟩
  · rw [j.w861383, w772004 hd, w772004 (g.1.map_ne_zero_iff.2 hd), X.w062493 g d hd]
  · rw [j.w861383, w239445 hφ, w239445 (hφ.w246182 g), X.w985462 g φ hφ]
  · exact (w028751 j.hom (j.w553964 Unit) _).symm.trans ((congrArg w560912.v463997 (w772004 (v107074 0))).trans X.mean)
  · exact (congrArg₂ w560912.w880964 (w772004 (v107074 0)) (w239445 (w689043 0))).mpr X.w224517
  · rw [w383751, w772004 (v107074 0), w772004 (v107074 1), X.w365569]
  · rw [w383751, w772004 (v107074 0), w239445 (w689043 1), X.w748445]
  · rw [w383751, w239445 (w689043 0), w239445 (w689043 1), X.w332361]
  · rw [box, box, w772004 e₀₁, w772004 (v107074 0), w772004 (v107074 1), X.w357752]
  · rw [box, box, w239445 w576212, w239445 (w689043 0), w239445 (w689043 1), X.w958428]

variable {ι : Type}
def v160903 (𝒢 : ι → v287062 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, w736061 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem w508787 (𝒢 : ι → v287062 a) (g : w921064 p) : ∀ U ∈ v160903 𝒢, (a.hom g).app Unit U ∈ v160903 𝒢 := by
  rintro _ ⟨i, t, ⟨v, w573381, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 w573381, by rw [← (𝒢 i).w062493 g v w573381]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.w246182 g, by rw [← (𝒢 i).w985462 g φ hφ]; rfl⟩⟩

theorem w268306 (O : v011500 K (w921064 p)) (𝒢 : ι → v287062 O.a) :
    ∃ (w848696 : v011500 K (w921064 p)) (j : w024512 w848696.a O.a) (w862875 : ι → v287062 w848696.a), (∀ i, Eqv ((w862875 i).w386463 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.w056596 (v160903 𝒢) Unit) ∧
      ∀ κ [Fintype κ], w848696.M.w056596 {S | j.hom.app Unit S ∈ v160903 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := w967016 O.a (v160903 𝒢) (w508787 𝒢)
  have mem : ∀ U ∈ v160903 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (w322504.w192982 _ _).2 (w322504.w872098 (.gen hU))
  choose w862875 w026968 using fun i => (𝒢 i).v768555 j
    (fun v w573381 => w322504.w156381 _ _ fun t => mem _ ⟨i, t, .inl ⟨v, w573381, rfl⟩⟩)
    fun φ hφ => w322504.w156381 _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, w862875, w026968, fun S => ?_, fun κ _ => w322504.w407930 fun U hU => ?_⟩
  · rw [hj]
    exact (w322504.w192982 _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem w482200 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : v747052.v968609 𝒰 κ B) :
    ∀ᶠ n in l, v747052.v968609 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → v287062 a} {Y : v287062 a} (h : ∀ i, v874542 (𝒢 i) Y)
include h

theorem w728651 : ∀ U ∈ v160903 𝒢, ∀ᶠ n in atTop, w560912.w911999 (Y.f n) (Y.h n) U := by
  have one : ∀ n, w864331 p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, w573381, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have w278090 : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact w278090.mono fun n hn => (h i).w381038 (w689043 n) (one n) w573381 (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).w569088 (w689043 n) (one n) hφ (.inl hn) t

theorem w730562 {S : M.Sub Unit} (hS : S ∈ M.w056596 (v160903 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    w560912.w911999 (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.w392085 g (w560912.v777704 S) = w560912.v777704 S := fun g => (w778365 _ _ S).trans (by rw [fix])
  refine (w064423 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (w482200 (𝒱 := fun n => {U | w560912.w911999 (Y.f n) (Y.h n) U}) (w728651 h) hB).exists
  have w403448 : w560912.w911999 (Y.f n) (Y.h n) B := w322504.w092001 (Y.w066619 (w689043 n) (by simp))
    (Y.w292090 (v107074 n)) (fun _ hU => hU) (w322504.w872098 hn)
  refine ⟨a.w392085 (w825630 p 0 n)⁻¹ (w560912.v777704 B), ?_, ?_⟩
  · have back : a.w392085 (w825630 p 0 n) (a.w392085 (w825630 p 0 n)⁻¹ (w560912.v777704 B)) = w560912.v777704 B := by
      rw [← w696799.w444935, mul_inv_cancel, w696799.w312175]
    rwa [Set.mem_ofPred_eq, w478944, ← a.w072574 (w825630 p 0 n), ← a.w072574 (w825630 p 0 n) _ (Y.h 0), back, Y.w463884,
      Y.w556330]
  · rw [← w560912.w403311] at hd
    rw [← fix' (w825630 p 0 n)⁻¹]
    exact ((w673103 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end w357961.w080701
