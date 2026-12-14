import Mathlib
import R.M94334
import R.M25534
import R.M47406
import R.M43716
import R.M66304
import R.M97060
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M17658
import R.M99909
import R.M80962
import R.M10459
import R.M91027
import R.M28420
import R.M91976
import R.M11996
import R.M17238
import R.M29989
import R.M96559
import R.M47130
import R.M89651
import R.M88987
import R.M07460
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w389887

theorem w905246 {X : Scheme.{u}} (d : w389887 X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.w512112 L i = L.map (d.v412612 i) ++ d.w512112 ([] : List X.IdealSheafData) i := by
  have h := d.w455864 L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem w721977 {X : Scheme.{u}} (d : w389887 X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (w424931 : ∀ t, t < d.length →
      K (t + 1) = w138317 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((w138317 (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((w138317 (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.v412612 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.v412612 s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.v412612 0 D := by rw [h0, w173812]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases w424931 n hlt with hh | hh
        · rw [hh, w487520]
          exact hsupp n hlt (d.v412612 n D) (K n) hle
        · rw [hh, w487520]
          intro y hy
          have h1 := w746250 (d.map n) (d.center n)
            (d.v412612 n D) hy
          have h2 := hle h1
          exact (w723165 ((K n).comap (d.map n)) y).1
            (le_trans ((w723165 (K n) _).2 h2)
              (w924105 (d.map n) (K n) y))
  exact key t ht

theorem w369904 {X : Scheme.{u}} (d : w389887 X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (w424931 : ∀ t, t < d.length →
      K (t + 1) = w138317 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.v412612 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine w721977 d D K h0 w424931 ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := w947660.w440212 (d.map i) (d.center i) A
  have := w947660.w440212 (d.map i) (d.center i) B
  rw [w805578, w805578]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end w389887

namespace w180780

private theorem w013150 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : w185976 A m = ∅) : w054139 k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := w556442 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.w241542 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ w185976 (w636749 k p (m - 1) A) 1 := by
    refine (w344998 _ y).2 ?_
    rw [← w716219]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem w117062 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : w827359 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => w636749 k p j A ^ c j) (List.range μ)).prod ≤
      w460834 k p A μ := by
  unfold w947660.w460834 w947660.w392226
  exact le_iSup
    (fun d : {e : ℕ → ℕ // w827359 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => w636749 k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem w705036 {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, w787969 I x = ⊤) → w787969 L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := w519673 (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, w826513, h I (by simp),
        ih (fun J w513829 => h J (by simp [w513829]))]
      simp

private theorem w153049 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : w185976 A μ = ∅) : w185976 (w460834 k p A μ) (w827359 μ) = ∅ := by
  have hE : 1 ≤ w827359 μ := w653332 μ
  have w171211 : w054139 k p A μ = ⊤ :=
    w013150 k p A μ hμ hempty
  have w180757 : ∀ y : ↥P, w787969 (w636749 k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← w716219, w171211]
    exact w708317 y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then w827359 μ else 0))
      = w827359 μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => w636749 k p j A ^ (if j = μ - 1 then w827359 μ else 0))
      (List.range μ)).prod ≤ w460834 k p A μ :=
    w117062 k p A μ
      (fun j => if j = μ - 1 then w827359 μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have w728137 : w787969 (List.map
      (fun j => w636749 k p j A ^ (if j = μ - 1 then w827359 μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine w705036 x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [w519673]
    split_ifs with w610183
    · rw [w610183, w180757 x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := w249284 hle x
  rw [w728137] at hmono
  have htop : w787969 (w460834 k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ w185976 (w460834 k p A μ) 1 :=
    w178857 (w460834 k p A μ) hE hx
  have hxs : x ∈ (w460834 k p A μ).support := (w344998 _ x).1 hx1
  exact ((w784718 _ x).1 hxs) htop

theorem w217990 (w254445 : w309387.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (w472461 : ∀ x : ↥P, w900427 A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : w636910 k p A μ H) :
    w636910 k p (w460834 k p A μ) (w827359 μ) H := by
  by_cases w713276 : (w185976 A μ).Nonempty
  · have hmax : w196291 A μ := ⟨(w152092 A μ).2 w472461, w713276⟩
    have hcs : w185976 (w460834 k p A μ) (w827359 μ) = w185976 A μ :=
      (w254445.w953772.w290880 k P p A μ hμ hmax (w827359 μ)
        (w653332 μ)).1
    have hmi : w054139 k p (w460834 k p A μ) (w827359 μ) = w054139 k p A μ :=
      w254445.w953772.w718269 k P p A μ hμ hmax (w827359 μ)
        (w653332 μ)
    intro x
    obtain ⟨U, w581553, hxU, w869464⟩ := hH x
    refine ⟨U, w581553, hxU, ?_⟩
    rcases w869464 with ⟨hdisj, htop⟩ | ⟨n, c, j, w721131, w691273⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, w721131, ?_⟩
      intro i
      rw [hmi]
      exact w691273 i
  · rw [Set.not_nonempty_iff_eq_empty] at w713276
    have hcs : w185976 (w460834 k p A μ) (w827359 μ) = ∅ :=
      w153049 k p A μ hμ w713276
    have h1 : w054139 k p A μ = ⊤ :=
      w013150 k p A μ hμ w713276
    have h2 : w054139 k p (w460834 k p A μ) (w827359 μ) = ⊤ :=
      w013150 k p (w460834 k p A μ) (w827359 μ)
        (w653332 μ) hcs
    intro x
    obtain ⟨U, w581553, hxU, w869464⟩ := hH x
    refine ⟨U, w581553, hxU, ?_⟩
    rcases w869464 with ⟨hdisj, htop⟩ | ⟨n, c, j, w721131, w691273⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, w721131, ?_⟩
      intro i
      rw [h2, ← h1]
      exact w691273 i

theorem w961802 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.w011900) := by
  have h := (w254445.w295505 S hV s.w134221 i hi).w921582
  simp at h
  with_unfolding_all exact h

theorem w748699 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.w011900) := by
  have h := (w254445.w295505 S hV s.w134221 i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem w819105 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (H : X.IdealSheafData) (i : ℕ) :
    w302673.w664967 s H i = s.tow389887.v412612 i H := by
  induction i with
  | zero =>
      rewrite [w302673.w893968, w389887.w173812]
      rfl
  | succ n ih =>
      rewrite [w302673.w481804, w389887.w487520, ih]
      rfl

theorem w501701 (S : w933046.{u})
    (u : w519411 S.w011900 S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : w059955 S.w011900 [H]) :
    w059955 (u.proj 0 ≫ S.w011900) [w302673.w664967 u H 0] := by
  have w424751 : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := w506919 S.w011900 u.isoZero [H] hH
  rw [w302673.w893968 u H, w424751]
  exact h

private theorem w137084 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem w777296 {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : w787969 (A ^ e) x ≠ ⊤ := (w784718 (A ^ e) x).1 hx
  refine (w784718 A x).2 ?_
  intro htop
  exact hx' (by rw [w519673, htop, ← Ideal.one_eq_top, one_pow])

private theorem w401123 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ w827359 μ ≤ w460834 k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have w579870 : w636749 k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then w827359 (n + 1) else 0)) = (n + 1) * w827359 (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : w827359 (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then w827359 (n + 1) else 0) := by
    rw [hsum]
    calc w827359 (n + 1) = 1 * w827359 (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * w827359 (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := w117062 k p A (n + 1)
    (fun j => if j = 0 then w827359 (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      w636749 k p j A ^ (if j = 0 then w827359 (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ w827359 (n + 1) ≤
      (List.map (fun j => w636749 k p j A ^ (if j = 0 then w827359 (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [w137084
      (fun j => w636749 k p j A ^ (if j = 0 then w827359 (n + 1) else 0)) hf n]
    simp [w579870]
  exact le_trans hA hle

theorem w048870 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (w937731 : w059955 (s.proj s.length ≫ S.w011900)
      (extra ++ (s.boundary s.length).drop keep)) :
    (w461099.w187242 S s hft extra keep).v225906 := by
  have w378092 := w254445.w295505 S hV s.w134221 s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case w921582 =>
    rw [w461099.w273132]
    exact hft
  case one_le_mult =>
    rw [w461099.w218998]
    exact w653332 S.mult
  case w004176 =>
    have h := w378092.w004176
    rw [w461099.w273132]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [w461099.w273132]
    exact w748699 w254445 S hV s s.length (le_refl s.length)
  case w240350 =>
    rw [w461099.w273132, w461099.w007961]
    exact w937731
  case w388907 =>
    have w449987 := w378092.w388907
    have hsupp : ((w134973.w674287 S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) :=
        w748699 w254445 S hV s s.length (le_refl s.length)
      have := hft
      have w462571 := w401123 S.base (s.proj s.length ≫ S.w011900)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone w462571)
        (w777296 (s.ideal s.length) (w827359 S.mult))
    rw [w134973.w722761]
    unfold w947660.w378854
    intro T hT hsub
    exact w449987 T hT (Set.Subset.trans hsub hsupp)

theorem w569533 (w361756 : w309387.{u}) (S : w933046.{u})
    (_hV : S.v225906) (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s hft extra keep).v225906)
    (u : w134973.w850615 S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((w389887.w572565 u.tow129261).obj i) := by
  have hi' : i ≤ u.tow129261.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.tow129261.v482225 i) :=
    w570236.w052950 w653086 hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.tow129261.v482225 i))

abbrev w281069 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : w134973.w850615 S s hft extra keep)
    (w062960 : (w389887.w572565 u.tow129261).w817765 (s.proj s.length ≫ S.w011900)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    w519411 (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (w389887.w572565 u.tow129261).w796055 (s.proj s.length ≫ S.w011900)
    (s.ideal s.length) S.mult (s.boundary s.length) w062960

theorem w469634 (w254445 : w309387.{u}) (P : ℕ → Prop) (T : w933046.{u})
    (h : w266125.v724991 P T) :
    (w461099.w679634 T h.valid).v225906 :=
  w254445.w747064 T h.valid h.w916535
    (w461099.w764050 T h.valid
      (w254445.w943460 T h.valid h.w916535))

theorem w438046 (w254445 : w309387.{u}) (P : ℕ → Prop) (T : w933046.{u})
    (h : w266125.v724991 P T) :
    ∀ x : ↥(w461099.w679634 T h.valid).scheme,
      w900427 (w461099.w679634 T h.valid).ideal x ≤
        ((w461099.w679634 T h.valid).mult : ℕ∞) := by
  have := h.valid.w921582
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : w196291 T.ideal T.mult :=
    ⟨(w152092 T.ideal T.mult).2 h.w916535, h.w518603⟩
  have H := w254445.w953772.w290880 T.base T.scheme T.w011900 T.ideal
    T.mult hμ hmax (w827359 T.mult) (w653332 T.mult)
  intro x
  exact (w682443 T.base T.w011900 (w461099.w830995 T h.valid)
    (w461099.w029786 T h.valid) x).trans_le (H.2 _)

theorem w759994 (w254445 : w309387.{u}) (P : ℕ → Prop)
    (T : w933046.{u}) (h : w266125.v724991 P T) :
    @w636910 (w461099.w679634 T h.valid).base _
      (w461099.w679634 T h.valid).scheme
      (w461099.w679634 T h.valid).w011900
      (w469634 w254445 P T h).w921582
      (w461099.w679634 T h.valid).ideal
      (w461099.w679634 T h.valid).mult
      (w461099.w347473 T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 T h.valid).w011900 :=
    (w469634 w254445 P T h).w921582
  have key := w254445.w506921 T h.valid
    (w461099.w764050 T h.valid
      (w254445.w943460 T h.valid h.w916535))
  rw [w461099.w435549]
  exact key

theorem w344590 (w254445 : w309387.{u}) (P : ℕ → Prop) (T : w933046.{u})
    (h : w266125.v724991 P T) :
    w059955 (w461099.w679634 T h.valid).w011900
      [w461099.w347473 T h.valid] :=
  w254445.w668150 T h.valid
    (w461099.w764050 T h.valid
      (w254445.w943460 T h.valid h.w916535))

end w180780

end w947660

end
