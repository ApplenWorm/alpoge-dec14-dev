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
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            w169061 := fun t A => hj _ ?_, w884161 := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, v747052.Hom.w107827, v747052.Hom.w102243, v747052.Hom.w922136, v747052.Hom.w696044]
  · exact (hs _ _).trans (by rw [φ.w169061, j.w169061]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.w884161, j.w884161]; exact congrArg _ (hs _ B).symm)

theorem w967016 (a : w696799 G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : w696799 G (M.gen 𝒰)) (j : w024512 a₀ a), j.hom = M.w831806 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.w831806 𝒰).app ι) :=
    fun ι _ => w322504.w166532 _ (w322504.w568828 M 𝒰)
  choose ψ e using fun g => w413899 (M.w831806 𝒰) inj ((a.hom g).comp (M.w831806 𝒰))
    fun ι _ A => (w322504.w192982 M 𝒰).2
      (w322504.w197793 (a.w553964 g ι) (h g) ((w322504.w192982 M 𝒰).1 ⟨A, rfl⟩))
  simp only [v747052.Hom.v179357] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            w553964 := fun g ι _ S => by have := a.w553964 g ι ((M.w831806 𝒰).app ι S); rwa [← e] at this },
    ⟨M.w831806 𝒰, fun ι _ S => w322504.w568828 M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
  {b : w696799 (w921064 p) N}
open v287062

theorem v287062.v768555 (j : w024512 b a) (X : v287062 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.w392085)
    (hH : ∀ φ, w736061 p φ → X.H φ ∈ Set.range j.w392085) : ∃ Y : v287062 b, Eqv (Y.w386463 j) X := by
  have inj : Function.Injective j.w392085 := (w673103 j.hom (j.w553964 Unit)).injective
  have box : ∀ x y, j.w392085 (x ⊞₂ y) = j.w392085 x ⊞₂ j.w392085 y := w127528 j.hom (j.w553964 Unit)
  have w383751 : ∀ x y, w530770 (j.w392085 x) (j.w392085 y) = w530770 x y := w314965 j.hom (j.w553964 Unit)
  have w224517 : ∀ {x y}, w560912.w880964 (j.w392085 x) (j.w392085 y) ↔ w560912.w880964 x y := w253856 j.hom (j.w553964 Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.w392085 (X.F v)
  let H φ := Function.invFun j.w392085 (X.H φ)
  have w507001 : ∀ v ≠ 0, j.w392085 (F v) = X.F v := fun v w573381 => Function.invFun_eq (hF v w573381)
  have w093005 : ∀ φ, w736061 p φ → j.w392085 (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have w085608 := w507001 _ (v107074 0)
  have f1 := w507001 _ (v107074 1)
  have h0 := w093005 _ (w689043 0)
  have h1 := w093005 _ (w689043 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
  have fin : w736061 p (w864331 p 0 + w864331 p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, w062493 := fun g d hd => inj ?_, w985462 := fun g φ hφ => inj ?_
            w306921 := fun c d hc => congrArg (Function.invFun j.w392085) (X.w306921 c d hc)
            w524043 := fun c φ hc => congrArg (Function.invFun j.w392085) (X.w524043 c φ hc)
            mean := ?_, w224517 := w224517.1 (by rw [w085608, h0]; exact X.w224517)
            w365569 := ?_, w748445 := ?_, w332361 := ?_, w357752 := inj ?_, w958428 := inj ?_ }, w085608, h0⟩
  · rw [j.w861383, w507001 d hd, X.w062493 g d hd, w507001 _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.w861383, w093005 φ hφ, X.w985462 g φ hφ]
    exact (w093005 _ (hφ.w246182 g)).symm
  · have := X.mean
    rw [← w085608] at this
    exact (w028751 j.hom (j.w553964 Unit) _).symm.trans this
  · rw [← w383751, w085608, f1]; exact X.w365569
  · rw [← w383751, w085608, h1]; exact X.w748445
  · rw [← w383751, h0, h1]; exact X.w332361
  · rw [box, box, w507001 _ ne, w085608, f1]; exact X.w357752
  · rw [box, box, w093005 _ fin, h0, h1]; exact X.w958428

variable {ι : Type}
def v160903 (𝒢 : ι → v287062 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, w736061 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem w508787 (𝒢 : ι → v287062 a) (g : w921064 p) :
    ∀ U ∈ v160903 𝒢, (a.hom g).app Unit U ∈ v160903 𝒢 := by
  rintro _ ⟨i, t, ⟨v, w573381, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 w573381,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).w062493 g v w573381)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.w246182 g, congrArg (fun x : M.F => x.step t) ((𝒢 i).w985462 g φ hφ)⟩⟩

theorem w268306 (O : v011500 K (w921064 p)) (𝒢 : ι → v287062 O.a) :
    ∃ (w848696 : v011500 K (w921064 p)) (j : w024512 w848696.a O.a) (w862875 : ι → v287062 w848696.a),
      (∀ i, Eqv ((w862875 i).w386463 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.w056596 (v160903 𝒢) Unit) ∧
      ∀ κ [Fintype κ], w848696.M.w056596 {S | j.hom.app Unit S ∈ v160903 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := w967016 O.a (v160903 𝒢) (w508787 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.w056596 (v160903 𝒢) Unit := by
    rw [hj]; exact w322504.w242669
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ v160903 𝒢) → x ∈ Set.range j.w392085 := fun x hx =>
    w322504.w156381 j.hom (j.w553964 Unit) fun t => range ▸ w322504.w872098 (.gen (hx t))
  choose w862875 w026968 using fun i => v287062.v768555 j (𝒢 i)
    (fun v w573381 => lift _ fun t => ⟨i, t, .inl ⟨v, w573381, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (v160903 𝒢), a₀, (w794493 j.w954380.tow976979).symm.trans O.one⟩, j, w862875, w026968,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact w322504.w907047

theorem w482200 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : v747052.v968609 𝒰 κ B) :
    ∀ᶠ n in l, v747052.v968609 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → v287062 a} {Y : v287062 a} (h : ∀ i, v874542 (𝒢 i) Y)
include h

theorem w728651 : ∀ U ∈ v160903 𝒢, ∀ᶠ n in atTop, w560912.w911999 (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, w573381, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).w381038 (w689043 n) (by simp) w573381 (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).w569088 (w689043 n) (by simp) hφ (.inl hn) t

theorem w730562 {S : M.Sub Unit} (hS : S ∈ M.w056596 (v160903 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    w560912.w911999 (Y.f 0) (Y.h 0) S := by
  refine (w064423 (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (w482200 (𝒱 := fun n => {U | w560912.w911999 (Y.f n) (Y.h n) U})
    (w728651 h) hB).exists
  have w044747 := w322504.w092001 (Y.w066619 (w689043 n) (by simp)) (Y.w292090 (v107074 n))
    (fun U hU => hU) (w322504.w872098 hn)
  set g := w825630 p 0 n
  have f : a.w392085 g (Y.f n) = Y.f 0 := by rw [Y.w062493 g _ (v107074 n)]; simp [g, w825630]
  have f' : a.w392085 g (Y.h n) = Y.h 0 := by
    rw [Y.w985462 g _ (w689043 n)]; exact congrArg Y.H (by simp [g, w825630])
  have d := w322504.w346664 (a.hom g) (a.w553964 g Unit) S B
  rw [fix g] at d
  refine ⟨w560912.v777704 ((a.hom g).app Unit B), ?_, ?_⟩
  · show w530770 _ (Y.f 0) + w530770 _ (Y.h 0) = 0
    rw [← f, ← f', ← w778365 (a.hom g) (a.w553964 g Unit), w696799.w392085, w314965, w696799.w392085, w314965]
    exact w044747
  · rw [← d, ← w560912.w403311] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end w357961.w080701
