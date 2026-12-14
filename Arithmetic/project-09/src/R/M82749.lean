import Mathlib
import R.M86799
import R.M97060
import R.M32175
import R.M26590
import R.M29553
import R.M04820
import R.M10459
import R.M23363
import R.M91027
import R.M11996
import R.M17816
import R.M37858
import R.M73015
import R.M17238
import R.M29989
import R.M96559
import R.M11070
import R.M35643
import R.M47130
import R.M07460
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w938805

def w028944 : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.w011900 = q → (T.w140027 Y q h).v225906

theorem w933108 :
    w028944.{u} ↔
      ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.w011900 = q → (T.w140027 Y q h).v225906 :=
  Iff.rfl

theorem w223084.w343685 (ci : w223084.{u}) :
    w028944.{u} :=
  ci.w358637

end w938805

namespace w461099

private theorem w755070 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [w784718] at hx ⊢
  intro hI
  refine hx ?_
  rw [w519673, hI, Ideal.top_pow]

private theorem w116272 {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem w186186 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ w392226 k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨w636749 k p n I, w459735 k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := w371671 k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [w116272] at h
  exact h

theorem w447893 (T : w933046.{u}) (w573381 : T.v225906)
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] :
    w029786 T w573381 = w947660.w460834 T.base T.w011900 T.ideal T.mult :=
  rfl

theorem w164071 (T : w933046.{u}) (w573381 : T.v225906) :
    w378854 (w029786 T w573381) := by
  have := w573381.w921582
  obtain ⟨J, hIJ, w513829⟩ :=
    w186186 T.base T.w011900 T.ideal T.mult (w827359 T.mult) w573381.one_le_mult
  have hle : J ^ w827359 T.mult ≤ w029786 T w573381 := by
    rw [w447893 T w573381, w338057]
    exact w513829
  have hnz := w573381.w388907
  rw [w027300] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := w755070 J (w827359 T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem w153143 (htf : w028962.{u}) (T : w933046.{u}) (w573381 : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    w900427 (w029786 T w573381) x ≤ ((w821039 T : ℕ) : ℕ∞) := by
  have := w573381.w921582
  have := w573381.charZero
  have := w573381.smooth
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · have htop : w029786 T w573381 = ⊤ := by
      rw [w447893 T w573381]
      exact w348693 T.base T.w011900 T.ideal w573381.one_le_mult hemp
    rw [htop, w915864]
    simp
  · have hmax : w196291 T.ideal T.mult :=
      ⟨(w152092 T.ideal T.mult).2 w472461, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.w290880.w916535 T.base T.scheme T.w011900
      T.ideal T.mult w573381.one_le_mult hmax (w827359 T.mult) (w653332 T.mult)
    rw [w152092] at hLE
    have h2 : w029786 T w573381 = w392226 T.base T.w011900 T.ideal T.mult (w827359 T.mult) := by
      rw [w447893 T w573381, w338057]
    rw [h2]
    exact hLE x

theorem w677322 (hpb : w938805.w028944.{u})
    (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w616451 T w573381) w573381.w921582
      (w029786 T w573381) (w821039 T)) :
    (w679634 T w573381).v225906 := by
  have hvt := w682550.w332902 T w573381 (w164071 T w573381)
  have hqc := w682550.w677545 T w573381 w926297
  rw [w682550.w676351 T w573381]
  exact @hpb (w682550.w485993 T w573381) hvt (w616451 T w573381).v333875
    (w830995 T w573381 ≫ T.w011900) (w830995 T w573381) (w461099.w230721 T w573381) hqc rfl

theorem w293694 (w310944 : w938805.w028944.{u})
    (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w616451 T w573381) w573381.w921582
      (w029786 T w573381) (w821039 T)) :
    w208929 (w679634 T w573381).w011900 (w347473 T w573381) := by
  refine w947660.w426211 (w347473 T w573381) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, w065814, hnone, hsome⟩ :=
    (w929430.w862026 T w573381 w926297 x).w196662
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end w461099

namespace w938805

theorem w440411 (htf : w028962.{u}) (hdim : w896550.{u})
    (hpb : w028944.{u}) : w309387.{u} := by
  refine
    { w417066 := ?_
      w083265 := ?_
      w653031 := ?_
      w943460 := ?_
      w582782 := ?_
      w295505 := ?_
      w192199 := ?_
      w604523 := ?_
      w747064 := ?_
      w506921 := ?_
      w668150 := ?_
      w953772 := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E w512847 hπ A A₁ μ hμ w280183 hsupp w592256 H hH
    exact w947660.w380308 k p π Z E w512847 hπ A A₁ μ hμ w280183
      hsupp w592256 H hH
  · intro X X₁ π Z hπ A A₁ μ w592256 hsupp
    exact w947660.v403970.w463351 π Z hπ A A₁ μ w592256 hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T w573381 w472461
    exact w682550.w456269 T w573381 (w461099.w153143 htf T w573381 w472461)
  · intro k _ P p _ Z H N w629971 w937731 w799734 w523757
    exact w947660.w965245 p Z H N w937731 w799734 w523757
  · intro T hT s i hi
    exact w933046.v225906.v538031 w653086 hT s i hi
  · intro T hT w472461 s i hi x
    exact w947660.w192199 T hT w472461 s i hi x
  · intro T w573381
    exact w682550.w604523 T w573381
  · intro T w573381 w661588 w926297
    exact w461099.w677322 hpb T w573381 w926297
  · intro T w573381 w926297 _
    exact w929430.w179154 T w573381 w926297
  · intro T w573381 w926297
    exact w929430.w959918 T w573381 w926297
      (w461099.w293694 hpb T w573381 w926297)

theorem w075111 (htf : w028962.{u}) (hdim : w896550.{u})
    (ci : w223084.{u}) : w309387.{u} :=
  w440411 htf hdim (w223084.w343685 ci)

end w938805

end w947660

end
